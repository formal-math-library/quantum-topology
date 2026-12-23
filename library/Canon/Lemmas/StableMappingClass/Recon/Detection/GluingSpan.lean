/-
The classes of a tangent family under gluing maps.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Recon.Detection.GluingStep
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.TangentFamily

/-!
# Tangent families under gluing maps

A class of a tangent family pulls back along a gluing map to a combination of classes of the
family on the curves glued.  For one separating join the combination is the linearised gluing
law, up to relabelling.

## Main definitions

* `StableMappingClass.Recon.vertexClasses Δ gs ns`: the classes of the family at the vertices.

## Main results

* `StableMappingClass.Recon.exists_pullback_edge`: the formula for one separating join.
* `StableMappingClass.Recon.pullback_mem_vertexClasses`: gluing maps preserve the classes of the
  family.
-/

open Function Set DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  {g n : ℕ} {ι : Type} [Fintype ι] {gs ns : ι → ℕ}

/-- The projection to a vertex. -/
abbrev vertexProjection (M : ModuliIntersectionData.{1}) (gs ns : ι → ℕ) (v : ι) :
    C(∀ v, M.space (gs v) (ns v), M.space (gs v) (ns v)) :=
  ⟨fun x => x v, continuous_apply v⟩

omit [Fintype ι] in
/-- One curve as a family indexed by a point. -/
theorem isGluing_unit {v₀ : ι} (hι : ∀ v, v = v₀) {a m : ℕ} {C : StableNodalCurve g n}
    {C₀ : StableNodalCurve a m} {J : Set (Sym2 (Fin m))} {L : Fin n → Fin m}
    (hC : C.IsGluing (ι := ι) (fun _ => C₀) (Sym2.map (fun i => ⟨v₀, i⟩) '' J)
      fun j => ⟨v₀, L j⟩) :
    C.IsGluing (ι := Unit) (fun _ => C₀) (Sym2.map (fun i => ⟨(), i⟩) '' J)
      fun j => ⟨(), L j⟩ := by
  obtain ⟨hcov, i, hi, hb, hn, hm⟩ := hC
  refine ⟨?_, fun _ => i v₀, fun _ => hi v₀, ⟨?_, fun y => ?_⟩, ?_, hm⟩
  · rintro ⟨⟨⟩, a⟩
    rcases hcov ⟨v₀, a⟩ with ⟨j, hj⟩ | ⟨_, ⟨z, hz, rfl⟩, hp⟩
    · exact Or.inl ⟨j, by simpa using hj⟩
    · obtain ⟨b, hb', hba⟩ := Sym2.mem_map.1 hp
      exact Or.inr ⟨_, ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨b, hb', by simpa using hba⟩⟩
  · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ h
    simpa using hb.1 (a₁ := ⟨v₀, x⟩) (a₂ := ⟨v₀, y⟩) h
  · obtain ⟨⟨v, x⟩, rfl⟩ := hb.2 y
    obtain rfl := hι v
    exact ⟨⟨(), x⟩, rfl⟩
  · rw [hn]
    simp only [← image_comp, comp_def, Sym2.map_map]
    exact congrArg (· ∪ _) (Subset.antisymm
      (iUnion_subset fun v => hι v ▸ subset_iUnion (fun _ : Unit => _) ())
      (iUnion_subset fun _ => subset_iUnion (fun v => Sym2.map (i v) '' C₀.nodePairs) v₀))

variable
  (hrel : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (C D : StableNodalCurve g n),
    D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) →
      e g n (M.relabel σ ((e g n).symm (.mk C))) = .mk D)
  (hsep : ∀ (gs ns : Bool → ℕ) (g n : ℕ) (h : gs false + gs true = g)
    (h' : ns false + ns true = n) (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1))
    (C : StableNodalCurve g n),
    C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)} (sepLeg ns h') →
      e g n (M.glueSep h h' ((e _ _).symm (.mk (Cs false)), (e _ _).symm (.mk (Cs true)))) = .mk C)
  (hnonsep : ∀ (g g' n : ℕ) (h : g' + 1 = g) (C₀ : StableNodalCurve g' (n + 2))
    (C : StableNodalCurve g n),
    C.IsGluing (ι := Unit) (fun _ => C₀)
      {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
      (fun j => ⟨(), j.castSucc.castSucc⟩) →
      e g n (M.glueNonsep h ((e _ _).symm (.mk C₀))) = .mk C)
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate} {w : ∀ _g n : ℕ, (Fin n → V) → ℂ} {q : ℕ}
  {Δ : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))}
  (hD : IsTangentFamily η hη w q Δ)

/-- **The classes of the family at the vertices**, pulled back to the family of curves. -/
def vertexClasses
    (Δ : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))
    (gs ns : ι → ℕ) : Submodule ℂ (ComplexCohomology (∀ v, M.space (gs v) (ns v))) :=
  Submodule.span ℂ (range fun p : Σ v, Fin (ns v) → V =>
    ComplexCohomology.pullback (vertexProjection M gs ns p.1) (Δ (gs p.1) (ns p.1) p.2))

omit [FiniteDimensional ℂ V] in
include hrel hD in
/-- One curve and no join: a relabelling. -/
theorem exists_pullback_single {v₀ : ι} (hι : ∀ v, v = v₀) {leg : Fin n → Σ v, Fin (ns v)}
    {G : C(∀ v, M.space (gs v) (ns v), M.space g n)}
    (h : IsGluingPattern gs ns g n ∅ leg) (hG : GluesAlong e G ∅ leg)
    (hs : ∀ v, 2 < 2 * gs v + ns v) :
    ∃ τ : Fin (ns v₀) ≃ Fin n, ∀ u, ComplexCohomology.pullback G (Δ g n u) =
      ComplexCohomology.pullback (vertexProjection M gs ns v₀) (Δ _ _ (u ∘ τ)) := by
  obtain ⟨a, rfl⟩ : ∃ a, gs = fun _ => a := ⟨gs v₀, funext fun v => congrArg gs (hι v)⟩
  obtain ⟨m, rfl⟩ : ∃ m, ns = fun _ => m := ⟨ns v₀, funext fun v => congrArg ns (hι v)⟩
  have hc : Fintype.card ι = 1 := Fintype.card_eq_one_iff.2 ⟨v₀, hι⟩
  obtain rfl : a = g := by simpa [hc] using h.genus_eq
  obtain rfl : m = n := by simpa [hc] using sum_eq_add_two_mul_ncard h (by simp)
  have hf : Bijective fun j => (leg j).2 := Finite.injective_iff_bijective.1 fun i j hij =>
    h.injective_leg (Sigma.ext ((hι _).trans (hι _).symm) (heq_of_eq hij))
  let σ : Equiv.Perm (Fin m) := (Equiv.ofBijective _ hf).symm
  have hleg : leg = fun j => ⟨v₀, σ.symm j⟩ :=
    funext fun j => Sigma.ext (hι _) (heq_of_eq rfl)
  rw [hleg] at h hG
  have hG' : GluesAlong e ((M.relabel σ).hom.comp
      (vertexProjection M (fun _ : ι => a) (fun _ => m) v₀)) ∅ fun j => ⟨v₀, σ.symm j⟩ := by
    intro Cs C hC
    obtain ⟨C₀, rfl⟩ : ∃ C₀, Cs = fun _ => C₀ :=
      ⟨Cs v₀, funext fun v => congrArg Cs (hι v)⟩
    refine hrel a m σ C₀ C ?_
    have := isGluing_unit (J := ∅) (L := σ.symm) hι (by rwa [image_empty])
    rwa [image_empty] at this
  refine ⟨σ, fun u => ?_⟩
  rw [hG.eq h hG', ← hD.relabel a m (hs v₀) σ u, singularCohomologyRingMap_map]

/-- No join within the groups and one between them. -/
theorem iUnion_image_empty_union {α β κ : Type*} {A : κ → Type*} (f : ∀ k, A k → β) (g : α → β)
    (z : α) : (⋃ k, f k '' (∅ : Set (A k))) ∪ g '' {z} = {g z} := by
  simp

omit [Fintype ι] in
/-- The pullback along a composite of two stages. -/
theorem pullback_stage {κ : Type} {μ : κ → Type} {ls ms : κ → ℕ} (β : (Σ k, μ k) ≃ ι)
    (G : ∀ k, C(∀ i, M.space (gs (β ⟨k, i⟩)) (ns (β ⟨k, i⟩)), M.space (ls k) (ms k))) (k : κ)
    (y : ComplexCohomology (M.space (ls k) (ms k))) :
    singularCohomologyRingMap ℂ (ContinuousMap.pi fun k => (G k).comp (restrictGroup gs ns β k))
      (singularCohomologyRingMap ℂ (vertexProjection M ls ms k) y) =
      singularCohomologyRingMap ℂ (restrictGroup gs ns β k)
        (singularCohomologyRingMap ℂ (G k) y) := by
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map]
  rfl

omit [FiniteDimensional ℂ V] in
include hrel hD in
/-- Permuted legs: a relabelling after the map. -/
theorem exists_pullback_perm {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg₀ : Fin n → Σ v, Fin (ns v)} {σ : Equiv.Perm (Fin n)}
    {G : C(∀ v, M.space (gs v) (ns v), M.space g n)}
    (h : IsGluingPattern gs ns g n joins (leg₀ ∘ σ.symm))
    (hG : GluesAlong e G joins (leg₀ ∘ σ.symm)) (hn : 2 < 2 * g + n)
    {G₀ : C(∀ v, M.space (gs v) (ns v), M.space g n)} (hG₀ : GluesAlong e G₀ joins leg₀) (u) :
    ComplexCohomology.pullback G (Δ g n u) = ComplexCohomology.pullback G₀ (Δ g n (u ∘ σ)) := by
  have hr : leg₀ = (leg₀ ∘ σ.symm) ∘ σ := by simp [comp_assoc]
  have h₀ : IsGluingPattern gs ns g n joins leg₀ :=
    { h with
      injective_leg := hr ▸ h.injective_leg.comp σ.injective
      leg_notMem := fun j => by simpa using h.leg_notMem (σ j)
      covers := fun p => (h.covers p).imp_left fun ⟨j, hj⟩ => ⟨σ.symm j, hj⟩ }
  let β : (Σ _ : Unit, ι) ≃ ι := ⟨Sigma.snd, fun v => ⟨(), v⟩, fun _ => rfl, fun _ => rfl⟩
  have hG' : GluesAlong e (gs := fun _ : Unit => g)
      ((M.relabel σ).hom.comp (vertexProjection M (fun _ : Unit => g) (fun _ => n) ())) ∅
      fun j => ⟨(), σ.symm j⟩ := fun Cs C hC => hrel g n σ (Cs ()) C hC
  have := GluesAlong.comp (μ := fun _ : Unit => ι) β (J := fun _ => joins) (L := fun _ => leg₀)
    (G := fun _ => G₀) (isGluingPattern_relabel g σ) (fun _ => h₀) hG' fun _ => hG₀
  rw [show (⋃ _ : Unit, Sym2.map (liftLabel ns β ()) '' joins) ∪
      Sym2.map (stageLabel β fun _ => leg₀) '' ∅ = joins by
      rw [iUnion_const, image_empty, union_empty, show liftLabel ns β () = id from rfl, Sym2.map_id,
        image_id],
    show stageLabel β (fun _ => leg₀) ∘ (fun j => (⟨(), σ.symm j⟩ : Σ _ : Unit, Fin n)) =
      leg₀ ∘ σ.symm from rfl] at this
  rw [hG.eq h this, ← hD.relabel g n hn σ u]
  exact (singularCohomologyRingMap_map ℂ (M.relabel σ).hom G₀ (Δ g n u)).symm

include hrel hnonsep hD in
/-- One curve and one join. -/
theorem pullback_mem_vertexClasses_loop {v₀ : ι} (hι : ∀ v, v = v₀)
    {p₁ p₂ : Σ v, Fin (ns v)} {leg : Fin n → Σ v, Fin (ns v)}
    {G : C(∀ v, M.space (gs v) (ns v), M.space g n)}
    (h : IsGluingPattern gs ns g n {s(p₁, p₂)} leg) (hG : GluesAlong e G {s(p₁, p₂)} leg)
    (hn : 1 ≤ n) (hs : ∀ v, 2 < 2 * gs v + ns v) (u) :
    ComplexCohomology.pullback G (Δ g n u) ∈ vertexClasses Δ gs ns := by
  obtain ⟨a, rfl⟩ : ∃ a, gs = fun _ => a := ⟨gs v₀, funext fun v => congrArg gs (hι v)⟩
  obtain ⟨m, rfl⟩ : ∃ m, ns = fun _ => m := ⟨ns v₀, funext fun v => congrArg ns (hι v)⟩
  have hc : Fintype.card ι = 1 := Fintype.card_eq_one_iff.2 ⟨v₀, hι⟩
  have ha : a + 1 = g := by simpa [hc] using h.genus_eq
  obtain rfl : m = n + 2 := by simpa [hc] using sum_eq_add_two_mul_ncard h (by simp)
  let β : (Σ _ : Unit, Unit) ≃ ι :=
    ⟨fun _ => v₀, fun _ => ⟨(), ()⟩, fun _ => rfl, fun v => (hι v).symm⟩
  let L : Fin (n + 2) → Σ _ : Unit, Fin (n + 2) := fun x =>
    ⟨(), Fin.snoc (α := fun _ => Fin (n + 2)) (Fin.snoc (α := fun _ => Fin (n + 2))
      (fun j => (leg j).2) p₁.2) p₂.2 x⟩
  have heta : ∀ x : Σ _ : ι, Fin (n + 2), (⟨v₀, x.2⟩ : Σ _ : ι, Fin (n + 2)) = x :=
    fun x => Sigma.ext (hι _).symm HEq.rfl
  have hL : Bijective L := by
    refine (Fintype.bijective_iff_surjective_and_card L).2 ⟨fun ⟨_, x⟩ => ?_, by simp⟩
    rcases h.covers ⟨v₀, x⟩ with ⟨j, hj⟩ | ⟨z, hz, hx⟩
    · exact ⟨j.castSucc.castSucc, by simp [L, hj]⟩
    · rw [mem_singleton_iff] at hz
      subst hz
      rcases Sym2.mem_iff.1 hx with e | e
      · exact ⟨(Fin.last n).castSucc, by simp [L, ← e]⟩
      · exact ⟨Fin.last _, by simp [L, ← e]⟩
  have hin : IsGluingPattern (ι := Unit) (fun _ => a) (fun _ => n + 2) a (n + 2) ∅ L :=
    { nonempty := ⟨()⟩
      injective_leg := hL.1
      not_isDiag := fun _ h => h.elim
      disjoint := fun _ h => h.elim
      leg_notMem := fun _ _ h => h.elim
      covers := fun p => Or.inl (hL.2 p)
      connected := fun v w => Subsingleton.elim v w ▸ .refl v
      genus_eq := by simp }
  obtain ⟨G₀, hG₀⟩ := exists_gluesAlong (e := e) hin
  obtain ⟨τ, hτ⟩ := exists_pullback_single (v₀ := ()) hrel hD (fun _ => rfl) hin hG₀
    fun _ => hs v₀
  have hG' : GluesAlong e (gs := fun _ : Unit => a)
      ((M.glueNonsep ha).hom.comp (vertexProjection M (fun _ : Unit => a) (fun _ => n + 2) ()))
      {s((⟨(), (Fin.last n).castSucc⟩ : Σ _ : Unit, Fin (n + 2)), ⟨(), Fin.last (n + 1)⟩)}
      (fun j => ⟨(), j.castSucc.castSucc⟩) := fun Cs C hC => hnonsep g a n ha (Cs ()) C hC
  have := GluesAlong.comp (μ := fun _ : Unit => Unit) β (J := fun _ => ∅) (L := fun _ => L)
    (gs := fun _ => a) (ns := fun _ => n + 2) (G := fun _ => G₀) (isGluingPattern_nonsep ha)
    (fun _ => hin) hG' fun _ => hG₀
  rw [show (⋃ _ : Unit, Sym2.map (liftLabel (fun _ => n + 2) β ()) '' ∅) ∪
      Sym2.map (stageLabel β fun _ => L) '' {s((⟨(), (Fin.last n).castSucc⟩ :
        Σ _ : Unit, Fin (n + 2)), ⟨(), Fin.last (n + 1)⟩)} = {s(p₁, p₂)} by
      rw [iUnion_image_empty_union]; simp [stageLabel, liftLabel, L, β, heta],
    show stageLabel β (fun _ => L) ∘ (fun j => (⟨(), j.castSucc.castSucc⟩ :
        Σ _ : Unit, Fin (n + 2))) = leg from funext fun j => by
      simp [stageLabel, liftLabel, L, β, heta]] at this
  obtain ⟨r, b⟩ : ∃ r, Nonempty (Module.Basis (Fin r) ℂ V) := ⟨_, ⟨Module.finBasis ℂ V⟩⟩
  rw [hG.eq h this, ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map,
    hD.glueNonsep g a n ha hn (hs v₀) r b.some, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine (congrArg (· ∈ vertexClasses Δ _ _) (pullback_stage (gs := fun _ => a)
    (ns := fun _ => n + 2) (ls := fun _ => a) (ms := fun _ => n + 2) β (fun _ => G₀) () _)).mpr ?_
  rw [hτ, singularCohomologyRingMap_map]
  exact Submodule.subset_span ⟨⟨v₀, _⟩, rfl⟩

omit [FiniteDimensional ℂ V] in
include hrel hsep hD in
/-- **One separating join**: the linearised gluing law up to relabelling. -/
theorem exists_pullback_edge (β₀ : Bool ≃ ι) {p : ∀ b, Fin (ns (β₀ b))}
    {leg : Fin n → Σ v, Fin (ns v)} {G : C(∀ v, M.space (gs v) (ns v), M.space g n)}
    (h : IsGluingPattern gs ns g n {s(⟨β₀ false, p false⟩, ⟨β₀ true, p true⟩)} leg)
    (hG : GluesAlong e G {s(⟨β₀ false, p false⟩, ⟨β₀ true, p true⟩)} leg)
    (hs : ∀ v, 2 < 2 * gs v + ns v) :
    ∃ (m : Bool → ℕ) (h' : m false + m true = n) (σ : Equiv.Perm (Fin n))
      (τ : ∀ b, Fin (ns (β₀ b)) ≃ Fin (m b + 1)),
      ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (u : Fin n → V),
        ComplexCohomology.pullback G (Δ g n (u ∘ σ.symm)) = ∑ i,
          (w (gs (β₀ true)) (m true + 1) (Fin.snoc
              (fun a => u (Fin.cast h' (Fin.natAdd (m false) a))) (η.dualBasis hη b i)) •
            ComplexCohomology.pullback (vertexProjection M gs ns (β₀ false))
              (Δ _ _ (Fin.snoc (fun a => u (Fin.cast h' (Fin.castAdd (m true) a))) (b i) ∘
                τ false)) +
          w (gs (β₀ false)) (m false + 1) (Fin.snoc
              (fun a => u (Fin.cast h' (Fin.castAdd (m true) a))) (b i)) •
            ComplexCohomology.pullback (vertexProjection M gs ns (β₀ true))
              (Δ _ _ (Fin.snoc (fun a => u (Fin.cast h' (Fin.natAdd (m false) a)))
                (η.dualBasis hη b i) ∘ τ true))) := by
  classical
  let m := fun b => ns (β₀ b) - 1
  have hm : ∀ b, m b + 1 = ns (β₀ b) := fun b => by
    have := (p b).pos
    simp only [m]
    omega
  have hg : gs (β₀ false) + gs (β₀ true) = g := by
    have := h.genus_eq
    rw [← Equiv.sum_comp β₀ gs, Fintype.card_congr β₀.symm, ncard_singleton] at this
    simp at this
    omega
  have h' : m false + m true = n := by
    have := sum_eq_add_two_mul_ncard h (by simp)
    rw [← Equiv.sum_comp β₀ ns, ncard_singleton] at this
    simp at this
    have := hm false
    have := hm true
    omega
  let ρ : ∀ b, Fin (m b + 1) ≃ Fin (ns (β₀ b)) := fun b =>
    (finCongr (hm b)).trans (Equiv.swap (finCongr (hm b) (Fin.last _)) (p b))
  have hρ : ∀ b, ρ b (Fin.last _) = p b := fun b => by simp [ρ]
  have hne : ∀ b a, ρ b (Fin.castSucc a) ≠ p b := fun b a e =>
    (Fin.castSucc_lt_last a).ne ((ρ b).injective (e.trans (hρ b).symm))
  -- the inner maps
  let β : (Σ _ : Bool, Unit) ≃ ι :=
    ⟨fun x => β₀ x.1, fun v => ⟨β₀.symm v, ()⟩, fun x => by simp, fun v => by simp⟩
  let L : ∀ b, Fin (m b + 1) → Σ _ : Unit, Fin (ns (β₀ b)) := fun b x => ⟨(), ρ b x⟩
  have hin : ∀ b, IsGluingPattern (ι := Unit) (fun _ => gs (β₀ b)) (fun _ => ns (β₀ b))
      (gs (β₀ b)) (m b + 1) ∅ (L b) := fun b =>
    { nonempty := ⟨()⟩
      injective_leg := fun x y e => (ρ b).injective (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
      not_isDiag := fun _ h => h.elim
      disjoint := fun _ h => h.elim
      leg_notMem := fun _ _ h => h.elim
      covers := fun ⟨_, x⟩ => Or.inl ⟨(ρ b).symm x, by simp [L]⟩
      connected := fun v w => Subsingleton.elim v w ▸ .refl v
      genus_eq := by simp }
  choose G₀ hG₀ using fun b => exists_gluesAlong (e := e) (hin b)
  choose τ hτ using fun b => exists_pullback_single (v₀ := ()) hrel hD (fun _ => rfl) (hin b)
    (hG₀ b) fun _ => hs _
  have hsf := hm false ▸ hs (β₀ false)
  have hst := hm true ▸ hs (β₀ true)
  -- the outer map
  have hG' : GluesAlong e (gs := fun b => gs (β₀ b)) (ns := fun b => m b + 1)
      ((M.glueSep hg h').hom.comp ((vertexProjection M _ _ false).prodMk
        (vertexProjection M _ _ true))) {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)}
      (sepLeg m h') := fun Cs C hC => hsep (fun b => gs (β₀ b)) m g n hg h' Cs C hC
  have hcomp := GluesAlong.comp (μ := fun _ : Bool => Unit) β (J := fun _ => ∅) (L := L)
    (G := G₀) (isGluingPattern_sep (fun b => gs (β₀ b)) m hg h') hin hG' hG₀
  rw [show (⋃ b, Sym2.map (liftLabel ns β b) '' ∅) ∪
      Sym2.map (stageLabel β L) '' {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)} =
        {s(⟨β₀ false, p false⟩, ⟨β₀ true, p true⟩)} from
      (iUnion_image_empty_union _ _ _).trans (by simp [stageLabel, liftLabel, β, L, hρ])] at hcomp
  set leg₀ := stageLabel β L ∘ sepLeg m h'
  have hrange : ∀ j, ∃ i, leg₀ i = leg j := fun j => by
    obtain ⟨⟨b, x⟩, hx⟩ : ∃ y : Σ b, Fin (ns (β₀ b)), (⟨β₀ y.1, y.2⟩ : Σ v, Fin (ns v)) = leg j :=
      (Equiv.sigmaCongrLeft (β := fun v => Fin (ns v)) β₀).surjective _
    obtain ⟨y, rfl⟩ := (ρ b).surjective x
    induction y using Fin.lastCases with
    | last =>
      refine absurd ?_ (h.leg_notMem j _ rfl)
      rw [← hx, hρ]
      cases b <;> simp
    | cast y =>
      cases b
      · refine ⟨Fin.cast h' (Fin.castAdd _ y), Eq.trans ?_ hx⟩
        have e : sepLeg m h' (Fin.cast h' (Fin.castAdd _ y)) = ⟨false, y.castSucc⟩ := by
          simp [sepLeg]
        exact congrArg (stageLabel β L) e
      · refine ⟨Fin.cast h' (Fin.natAdd _ y), Eq.trans ?_ hx⟩
        have e : sepLeg m h' (Fin.cast h' (Fin.natAdd _ y)) = ⟨true, y.castSucc⟩ := by
          simp [sepLeg]
        exact congrArg (stageLabel β L) e
  choose π hπ using hrange
  let σ : Equiv.Perm (Fin n) := (Equiv.ofBijective π (Finite.injective_iff_bijective.1
    fun i j e => h.injective_leg (by rw [← hπ, e, hπ]))).symm
  have hleg : leg = leg₀ ∘ σ.symm := funext fun j => (hπ j).symm
  rw [hleg] at h hG
  refine ⟨m, h', σ, τ, fun r b u => ?_⟩
  rw [exists_pullback_perm hrel hD h hG (two_lt_of_isGluingPattern h (by simp) hs) hcomp,
    show (u ∘ σ.symm) ∘ σ = u by simp [comp_assoc], ← singularCohomologyRingMap_map,
    ← singularCohomologyRingMap_map, hD.glueSep g n _ _ _ _ hg h' hsf hst r b u, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_smul]
  congr 2
  · conv_lhs => arg 2; rw [singularCohomologyRingMap_map]
    refine (pullback_stage β G₀ false _).trans ?_
    rw [hτ, singularCohomologyRingMap_map]
    rfl
  · conv_lhs => arg 2; rw [singularCohomologyRingMap_map]
    refine (pullback_stage β G₀ true _).trans ?_
    rw [hτ, singularCohomologyRingMap_map]
    rfl

include hrel hsep hnonsep hD in
/-- At most one join. -/
theorem pullback_mem_vertexClasses_of_ncard_le_one {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} {G : C(∀ v, M.space (gs v) (ns v), M.space g n)}
    (h : IsGluingPattern gs ns g n joins leg) (hG : GluesAlong e G joins leg)
    (h1 : joins.ncard ≤ 1) (hn : 1 ≤ n) (hs : ∀ v, 2 < 2 * gs v + ns v) (u) :
    ComplexCohomology.pullback G (Δ g n u) ∈ vertexClasses Δ gs ns := by
  rcases joins.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨v₀⟩ := h.nonempty
    have hι : ∀ v, v = v₀ := fun v => by
      induction h.connected v v₀ with
      | rel a b hab => obtain ⟨z, hz, -⟩ := hab; exact hz.elim
      | refl a => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    obtain ⟨τ, hτ⟩ := exists_pullback_single hrel hD hι h hG hs
    rw [hτ]
    exact Submodule.subset_span ⟨⟨v₀, _⟩, rfl⟩
  · obtain ⟨z, rfl⟩ := ncard_eq_one.1 (le_antisymm h1 ((ncard_pos (toFinite _)).2 hne))
    induction z using Sym2.ind with | _ a b => ?_
    have hab : ∀ v, v = a.1 ∨ v = b.1 := fun v => by
      suffices ∀ x y, Relation.EqvGen (fun x y => ∃ z ∈ ({s(a, b)} : Set (Sym2 (Σ v, Fin (ns v)))),
          ∃ p ∈ z, ∃ q ∈ z, p.1 = x ∧ q.1 = y) x y →
          ((x = a.1 ∨ x = b.1) ↔ (y = a.1 ∨ y = b.1)) from
        (this _ _ (h.connected a.1 v)).1 (Or.inl rfl)
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        obtain ⟨z, rfl, p, hp, q, hq, rfl, rfl⟩ := hxy
        exact iff_of_true ((Sym2.mem_iff.1 hp).imp (congrArg Sigma.fst) (congrArg Sigma.fst))
          ((Sym2.mem_iff.1 hq).imp (congrArg Sigma.fst) (congrArg Sigma.fst))
      | refl a => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    by_cases hv : a.1 = b.1
    · exact pullback_mem_vertexClasses_loop hrel hnonsep hD
        (fun v => (hab v).elim id fun e => e.trans hv.symm) h hG hn hs u
    · obtain ⟨av, ai⟩ := a
      obtain ⟨bv, bi⟩ := b
      let β₀ : Bool ≃ ι := Equiv.ofBijective (fun x => bif x then bv else av)
        ⟨fun x y e => by cases x <;> cases y <;> simp_all [eq_comm],
          fun v => (hab v).elim (fun e => ⟨false, e.symm⟩) fun e => ⟨true, e.symm⟩⟩
      obtain ⟨m, h', σ, τ, hf⟩ := exists_pullback_edge hrel hsep hD β₀
        (p := Bool.rec (motive := fun x => Fin (ns (β₀ x))) ai bi) h hG hs
      have hu := hf _ (Module.finBasis ℂ V) (u ∘ σ)
      rw [show (u ∘ σ) ∘ σ.symm = u by simp [comp_assoc]] at hu
      rw [hu]
      exact Submodule.sum_mem _ fun i _ => add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨β₀ false, _⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨β₀ true, _⟩, rfl⟩))

omit [Fintype ι] in
/-- In a pattern with a leg every part has a point. -/
theorem one_le_of_isGluingPattern {κ : Type} [Fintype κ] {ls ms : κ → ℕ}
    {J : Set (Sym2 (Σ k, Fin (ms k)))} {L : Fin n → Σ k, Fin (ms k)}
    (h : IsGluingPattern ls ms g n J L) (hn : 1 ≤ n) (k : κ) : 1 ≤ ms k := by
  by_contra h0
  have hk : ∀ p : Σ k, Fin (ms k), p.1 ≠ k := by
    rintro ⟨j, i⟩ rfl
    exact absurd i.2 (by simp only at h0 ⊢; omega)
  refine hk (L ⟨0, hn⟩) ?_
  suffices ∀ x y, Relation.EqvGen (fun x y => ∃ z ∈ J, ∃ p ∈ z, ∃ q ∈ z, p.1 = x ∧ q.1 = y) x y →
      (x = k ↔ y = k) from (this _ _ (h.connected k _)).1 rfl
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨z, -, p, -, q, -, rfl, rfl⟩ := hxy
    exact iff_of_false (hk p) (hk q)
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hrel hsep hnonsep hD in
/-- **Along a gluing map the classes of a tangent family are combinations of its classes at the
vertices.** -/
theorem pullback_mem_vertexClasses {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} {G : C(∀ v, M.space (gs v) (ns v), M.space g n)}
    (h : IsGluingPattern gs ns g n joins leg) (hG : GluesAlong e G joins leg)
    (hn : 1 ≤ n) (hs : ∀ v, 2 < 2 * gs v + ns v) (u) :
    ComplexCohomology.pullback G (Δ g n u) ∈ vertexClasses Δ gs ns := by
  induction hk : joins.ncard using Nat.strong_induction_on generalizing ι with
  | _ k ih => ?_
  by_cases h1 : joins.ncard ≤ 1
  · exact pullback_mem_vertexClasses_of_ncard_le_one hrel hsep hnonsep hD h hG h1 hn hs u
  obtain ⟨κ, _, μ, _, β, ls, ms, J', L', J, L, h', hin, hlt, rfl, rfl⟩ :=
    exists_contraction h (nonempty_of_ncard_ne_zero (by omega))
  obtain ⟨G', hG'⟩ := exists_gluesAlong (e := e) h'
  choose G₀ hG₀ using fun k => exists_gluesAlong (e := e) (hin k).1
  have hst : ∀ k, 2 < 2 * ls k + ms k := fun k =>
    two_lt_of_isGluingPattern (hin k).1 (hin k).2 fun i => hs _
  rw [hG.eq h (GluesAlong.comp β h' (fun k => (hin k).1) hG' hG₀), ← singularCohomologyRingMap_map]
  have hmem := ih _ (hk ▸ hlt) h' hG' hst rfl
  refine (Submodule.span_le (p := (vertexClasses Δ gs ns).comap
    (ComplexCohomology.pullback (ContinuousMap.pi fun k =>
      (G₀ k).comp (restrictGroup gs ns β k))).toLinearMap)).2 ?_ hmem
  rintro _ ⟨⟨k, v⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, pullback_stage]
  refine (Submodule.span_le (p := (vertexClasses Δ gs ns).comap
    (ComplexCohomology.pullback (restrictGroup gs ns β k)).toLinearMap)).2 ?_
    (pullback_mem_vertexClasses_of_ncard_le_one hrel hsep hnonsep hD (hin k).1 (hG₀ k) (hin k).2
      (one_le_of_isGluingPattern h' hn k) (fun i => hs _) v)
  rintro _ ⟨⟨i, v'⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, singularCohomologyRingMap_map]
  exact Submodule.subset_span ⟨⟨β ⟨k, i⟩, v'⟩, rfl⟩

end StableMappingClass.Recon
