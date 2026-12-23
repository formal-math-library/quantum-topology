/-
Forgetting the last marked point is continuous.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Components
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Step
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Descent
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ForgetNearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CoordinateSystem

/-!
# Continuity of forgetting a point

A map into a regular space is continuous when, at every point, it tends to its value along a dense
set.  Near a stable curve forget the last mark of smooth curves.  If the curve stays stable, a
deformation onto it is one onto the curve without the mark.  If the sphere of the mark is
contracted, the smooth curves are nearly within the curve without the mark, so without that
sphere, so nearly within the stabilised curve, and curves nearly within a stable curve tend to it.

## Main results

* `continuous_of_tendsto_nhdsWithin_dense`, `continuous_forgetClass`.
-/

open Function Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- A map into a regular space is continuous when it tends to its value along a dense set. -/
theorem continuous_of_tendsto_nhdsWithin_dense {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [RegularSpace Y] {A : Set X} (hA : Dense A) {f : X → Y}
    (h : ∀ x, Tendsto f (𝓝[A] x) (𝓝 (f x))) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => (closed_nhds_basis (f x)).tendsto_right_iff.2 ?_
  rintro N ⟨hN, hNc⟩
  obtain ⟨V, hVo, hxV, hV⟩ := mem_nhdsWithin.1 (h x hN)
  filter_upwards [hVo.mem_nhds hxV] with y hy
  have : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hA y)
  exact hNc.mem_of_tendsto (h y)
    (mem_of_superset (inter_mem_nhdsWithin A (hVo.mem_nhds hy)) fun w hw => hV ⟨hw.2, hw.1⟩)

/-- The special points of a curve other than its last mark. -/
abbrev keptSpecial (C' : StableNodalCurve g (n + 1)) :
    (Fin C'.nodes × Bool) ⊕ Fin n → C'.carrier :=
  Sum.elim (toNodalCurve C').branch C'.mark ∘ Sum.map id Fin.castSucc

/-- They are different points. -/
theorem injective_keptSpecial (C' : StableNodalCurve g (n + 1)) : Injective (keptSpecial C') :=
  ((toNodalCurve C').injective_branch.sumElim C'.injective_mark
    fun p i h => C'.mark_ne_branch i p h.symm).comp
      (injective_id.sumMap (Fin.castSucc_injective n))

/-- A branch has an index. -/
theorem exists_branch_eq {C : StableNodalCurve g n} {x : C.carrier} (hx : x ∈ C.branchSet) :
    ∃ k b, (toNodalCurve C).branch (k, b) = x := by
  rw [← toNodalCurve_branchSet] at hx
  obtain ⟨⟨k, b⟩, rfl⟩ := hx
  exact ⟨k, b, rfl⟩

/-- The two branches of a node form a node pair. -/
theorem branch_pair_mem (C : StableNodalCurve g n) (k : Fin C.nodes) (b : Bool) :
    s((toNodalCurve C).branch (k, !b), (toNodalCurve C).branch (k, b)) ∈ C.nodePairs := by
  cases b
  · exact ⟨k, Sym2.eq_swap⟩
  · exact ⟨k, rfl⟩

/-- **Data that are a stabilised curve up to names.**  Data on the range of the embedding of `C`
with its pairs and marks give coordinates of `C` that keep curves nearly within, by the same
maps. -/
theorem exists_coordinates_of_range {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n}
    {i : C.carrier → C'.carrier} (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hi' : IsOpenEmbedding i)
    {U : TopologicalSpace.Opens C'.carrier} (hU : range i = U) {κ : Type*}
    {e : (κ × Bool) ⊕ Fin n → (Fin C'.nodes × Bool) ⊕ Fin n} (he : Injective e)
    (hin : ∀ s, keptSpecial C' (e s) ∈ U)
    (hpairs : Sym2.map i '' C.nodePairs = range fun j =>
      s(keptSpecial C' (e (.inl (j, false))), keptSpecial C' (e (.inl (j, true)))))
    (hmarks : ∀ m, i (C.mark m) = keptSpecial C' (e (.inr m)))
    {z' : (κ × Bool) ⊕ Fin n → OpenPartialHomeomorph U ℂ}
    (hz' : IsCoordinateSystem (fun s => (⟨_, hin s⟩ : U)) z') :
    ∃ zC, IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) zC ∧
      ∀ (r ε : ℝ) (D : StableNodalCurve g n) (h : C'.carrier → D.carrier),
        IsNearlyWithinBy z' r ε D (h ∘ Subtype.val) → IsNearlyWithinBy zC r ε D (h ∘ i) := by
  have hne : Nonempty C.carrier :=
    let ⟨q⟩ := C.connected.toNonempty
    ⟨q.out⟩
  have : Nonempty U := ⟨⟨i hne.some, hU.subset (mem_range_self _)⟩⟩
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_range_eq hi hi'
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
    U.isOpen.isOpenEmbedding_subtypeVal (hU.trans Subtype.range_coe.symm)
  have hp' : Injective fun s => (⟨_, hin s⟩ : U) := fun s t hst =>
    he (injective_keptSpecial C' (congrArg Subtype.val hst))
  obtain ⟨zC, hzC, hC⟩ := exists_renamed_coordinates hz' hp' φ
    (q := Sum.elim (toNodalCurve C).branch C.mark)
    ((toNodalCurve C).injective_branch.sumElim C.injective_mark
      fun p m h => C.mark_ne_branch m p h.symm)
    (by
      refine (Sym2.map.injective Subtype.val_injective).image_injective ?_
      rw [← range_comp, ← range_comp]
      simp only [comp_def, Sym2.map_mk, Sum.elim_inl, hφ]
      refine Eq.trans ?_ hpairs
      rw [StableNodalCurve.nodePairs, ← range_comp]
      rfl)
    fun m => Subtype.ext ((hφ _).trans (hmarks m))
  refine ⟨zC, hzC, fun r ε D h hD => ?_⟩
  rw [show h ∘ i = (h ∘ Subtype.val) ∘ φ.toEquiv from funext fun x => congrArg h (hφ x).symm]
  exact hC r ε D _ hD

/-- **The stabilised curve as data.**  When the sphere of the last mark is contracted, a curve
nearly within the data without that mark is, for small radii, nearly within the stabilisation, by
the restricted map. -/
theorem exists_limit_coordinates (h : 2 < 2 * g + n) {C' : StableNodalCurve g (n + 1)}
    {C : StableNodalCurve g n} {i : C.carrier → C'.carrier}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hi' : IsOpenEmbedding i)
    (hg : Surface.genus (connectedComponent (C'.mark (Fin.last n))) = 0)
    (hc : ((range C'.mark ∪ C'.branchSet) ∩
      connectedComponent (C'.mark (Fin.last n))).ncard = 3)
    (hr : range i = (connectedComponent (C'.mark (Fin.last n)))ᶜ)
    (hn : Sym2.map i '' C.nodePairs =
      stabilisedPairs C' (connectedComponent (C'.mark (Fin.last n))))
    (hm : ∀ j, (C'.mark (Fin.castSucc j) ∉ connectedComponent (C'.mark (Fin.last n)) ∧
        i (C.mark j) = C'.mark (Fin.castSucc j)) ∨
      (C'.mark (Fin.castSucc j) ∈ connectedComponent (C'.mark (Fin.last n)) ∧
        ∃ p ∈ connectedComponent (C'.mark (Fin.last n)), s(i (C.mark j), p) ∈ C'.nodePairs))
    {z : (Fin C'.nodes × Bool) ⊕ Fin (n + 1) → OpenPartialHomeomorph C'.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim (toNodalCurve C').branch C'.mark) z) :
    ∃ zC, IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) zC ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (ε : ℝ) (D : StableNodalCurve g n) (f : C'.carrier → D.carrier),
        IsNearlyWithinBy (fun s => z (Sum.map id Fin.castSucc s)) r ε D f →
          IsNearlyWithinBy zC r ε D (f ∘ i) := by
  classical
  rw [ncard_special_eq] at hc
  obtain ⟨a, x, hxS, hxb, hax, haP, y, hyx, hS, hy⟩ :=
    exists_pair_data h hg (show (otherSpecial C').ncard = 2 by omega)
  have := C'.compactSpace
  set P := connectedComponent (C'.mark (Fin.last n))
  have hPo : IsClopen P := isClopen_component C' _
  let U : TopologicalSpace.Opens C'.carrier := ⟨Pᶜ, hPo.compl.isOpen⟩
  have hUc : IsClopen (U : Set C'.carrier) := hPo.compl
  have hUe : ((U : Set C'.carrier))ᶜ = P := compl_compl P
  have hconn : IsConnected ((U : Set C'.carrier))ᶜ := hUe ▸ isConnected_connectedComponent
  have hgen : Surface.genus ↥(((U : Set C'.carrier))ᶜ) = 0 := by rw [hUe]; exact hg
  have : Nonempty U := ⟨⟨a, haP⟩⟩
  have hw : IsCoordinateSystem (keptSpecial C') fun s => z (Sum.map id Fin.castSucc s) :=
    ⟨fun s => hz.1 _, hz.2.comp_of_injective (injective_id.sumMap (Fin.castSucc_injective n))⟩
  have hinj := injective_keptSpecial C'
  have hkept : ∀ s, keptSpecial C' s ∈ P → keptSpecial C' s = x ∨ keptSpecial C' s = y :=
    fun s hs => by
    have hmem : keptSpecial C' s ∈ range (C'.mark ∘ Fin.castSucc) ∪ C'.branchSet := by
      rcases s with p | m
      · exact .inr (toNodalCurve_branchSet C' ▸ mem_range_self p)
      · exact .inl ⟨m, rfl⟩
    exact hS.subset (show keptSpecial C' s ∈ otherSpecial C' from ⟨hmem, hs⟩)
  have hyS : y ∈ otherSpecial C' := by simp [hS]
  obtain ⟨k, bk, rfl⟩ := exists_branch_eq hxb
  have hkept' : ∀ p ∈ P, p ∈ C'.branchSet →
      p = (toNodalCurve C').branch (k, bk) ∨ p = y := fun p hp hpb => by
    simpa using hS.subset (show p ∈ otherSpecial C' from ⟨.inr hpb, hp⟩)
  have ha : a = (toNodalCurve C').branch (k, !bk) := eq_of_pairs hax (branch_pair_mem C' k bk)
  rcases hy with ⟨i₀, rfl⟩ | ⟨hyb, b, hb, hba, hbP⟩
  · -- a branch and a mark
    have hU : ∀ s, keptSpecial C' s ∈ U ↔ s ≠ .inl (k, bk) ∧ s ≠ .inr i₀ := fun s => by
      refine ⟨fun hs => ⟨?_, ?_⟩, fun hs hsP => ?_⟩
      · rintro rfl
        exact hs hxS.2
      · rintro rfl
        exact hs hyS.2
      · rcases hkept s hsP with h1 | h1
        · exact hs.1 (hinj (a₂ := .inl (k, bk)) h1)
        · exact hs.2 (hinj (a₂ := .inr i₀) h1)
    let φ : {j // j ≠ k} → Fin C'.nodes := Subtype.val
    let e : ({j // j ≠ k} × Bool) ⊕ Fin n → (Fin C'.nodes × Bool) ⊕ Fin n :=
      Sum.elim (fun s => .inl (φ s.1, s.2)) fun m => if m = i₀ then .inl (k, !bk) else .inr m
    have he : Injective e := by
      rintro (⟨⟨j, hj⟩, β⟩ | m) (⟨⟨j', hj'⟩, β'⟩ | m') heq <;>
        simp only [e, φ, Sum.elim_inl, Sum.elim_inr] at heq
      · simp_all
      · split_ifs at heq with h1
        · grind
      · split_ifs at heq with h1
        · grind
      · split_ifs at heq <;> simp_all
    have hin : ∀ s, keptSpecial C' (e s) ∈ U := by
      rintro (⟨⟨j, hj⟩, β⟩ | m) <;> refine (hU _).2 ?_
      · simp [e, φ, hj]
      · by_cases hmi : m = i₀ <;> simp [e, hmi]
    obtain ⟨z', hz', hsymm⟩ := exists_restrict (U := U) hw hUc he hin
    refine (exists_coordinates_of_range hi hi' hr he hin ?_ (fun m => ?_) hz').imp
      fun zC ⟨hzC, hC⟩ => ⟨hzC, ?_⟩
    rotate_left 2
    · -- the small radii
      filter_upwards [eventually_restrict_markedSphere (g := g) (φ := φ) hinj hw hUc hconn hgen hU
        Subtype.val_injective Subtype.range_coe hsymm (fun _ _ => rfl) (if_pos rfl)
        fun m hm => if_neg hm] with r hr' ε D f hf
      exact hC r ε D f (hr' ε D f hf)
    · rw [hn]
      refine Subset.antisymm ?_ ?_
      · rintro w (⟨⟨j, rfl⟩, hw'⟩ | ⟨a', b', p, q, hp, hq, hpq, -, -, hap, hbq, -⟩)
        · refine ⟨⟨j, ?_⟩, rfl⟩
          rintro rfl
          cases bk
          · exact hw' _ (Sym2.mem_mk_left _ _) hxS.2
          · exact hw' _ (Sym2.mem_mk_right _ _) hxS.2
        · have honly : ∀ p ∈ P, p ∈ C'.branchSet → p = (toNodalCurve C').branch (k, bk) :=
            fun p hp hpb => (hkept' p hp hpb).resolve_right fun he' =>
              mark_notMem_branchSet C' _ (he' ▸ hpb)
          exact absurd ((honly p hp (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩)).trans
            (honly q hq (mem_branchSet_iff.2 ⟨_, hbq, Sym2.mem_mk_right _ _⟩)).symm) hpq
      · rintro _ ⟨⟨j, hj⟩, rfl⟩
        refine .inl ⟨⟨j, rfl⟩, fun p hp => ?_⟩
        rcases Sym2.mem_iff.1 hp with rfl | rfl
        · exact hin (.inl (⟨j, hj⟩, false))
        · exact hin (.inl (⟨j, hj⟩, true))
    · rcases hm m with ⟨hmP, hme⟩ | ⟨hmP, p, hp, hpe⟩
      · have hmi : m ≠ i₀ := fun hh => hmP (hh ▸ hyS.2)
        simp only [e, Sum.elim_inr, if_neg hmi]
        exact hme
      · have hmi : m = i₀ := by
          rcases hkept (.inr m) hmP with h1 | h1
          · exact absurd (hinj (a₂ := .inl (k, bk)) h1) Sum.inr_ne_inl
          · exact Sum.inr.inj (hinj (a₂ := .inr i₀) h1)
        have hpb : p ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, hpe, Sym2.mem_mk_right _ _⟩
        obtain rfl := (hkept' p hp hpb).resolve_right fun he' =>
          mark_notMem_branchSet C' _ (he' ▸ hpb)
        simp only [e, Sum.elim_inr, if_pos hmi]
        exact (eq_of_pairs hpe hax).trans ha
  · -- two branches
    obtain ⟨l, bl, rfl⟩ := exists_branch_eq hyb
    have hb' : b = (toNodalCurve C').branch (l, !bl) := eq_of_pairs hb (branch_pair_mem C' l bl)
    have hkl : k ≠ l := by
      rintro rfl
      have hbl : bl = !bk := by
        cases bl <;> cases bk <;> first | rfl | exact absurd rfl hyx
      rw [hbl, Bool.not_not] at hb'
      exact hbP (hb' ▸ hxS.2)
    have hU : ∀ s, keptSpecial C' s ∈ U ↔ s ≠ .inl (k, bk) ∧ s ≠ .inl (l, bl) := fun s => by
      refine ⟨fun hs => ⟨?_, ?_⟩, fun hs hsP => ?_⟩
      · rintro rfl
        exact hs hxS.2
      · rintro rfl
        exact hs hyS.2
      · rcases hkept s hsP with h1 | h1
        · exact hs.1 (hinj (a₂ := .inl (k, bk)) h1)
        · exact hs.2 (hinj (a₂ := .inl (l, bl)) h1)
    let φ : {j // j ≠ l} → Fin C'.nodes := Subtype.val
    let e : ({j // j ≠ l} × Bool) ⊕ Fin n → (Fin C'.nodes × Bool) ⊕ Fin n :=
      Sum.elim (fun s => if φ s.1 = k ∧ s.2 = bk then .inl (l, !bl) else .inl (φ s.1, s.2)) .inr
    have he : Injective e := by
      rintro (⟨⟨j, hj⟩, β⟩ | m) (⟨⟨j', hj'⟩, β'⟩ | m') heq <;>
        simp only [e, φ, Sum.elim_inl, Sum.elim_inr] at heq
      · split_ifs at heq <;> grind
      · split_ifs at heq
      · split_ifs at heq
      · simp_all
    have hin : ∀ s, keptSpecial C' (e s) ∈ U := by
      rintro (⟨⟨j, hj⟩, β⟩ | m) <;> refine (hU _).2 ?_
      · by_cases hjk : j = k ∧ β = bk
        · simp [e, φ, hjk.1, hjk.2, Ne.symm hkl]
        · simp [e, φ, hjk, hj]
      · simp [e]
    obtain ⟨z', hz', hsymm⟩ := exists_restrict (U := U) hw hUc he hin
    refine (exists_coordinates_of_range hi hi' hr he hin ?_ (fun m => ?_) hz').imp
      fun zC ⟨hzC, hC⟩ => ⟨hzC, ?_⟩
    rotate_left 2
    · -- the small radii
      filter_upwards [eventually_restrict_bridge (g := g) (φ := φ) hinj hw hUc hconn hgen hkl hU
        Subtype.val_injective Subtype.range_coe hsymm (fun j hj => if_pos ⟨hj, rfl⟩)
        (fun j β hj => if_neg hj) fun _ => rfl] with r hr' ε D f hf
      exact hC r ε D f (hr' ε D f hf)
    · have hk' : s(keptSpecial C' (e (.inl (⟨k, hkl⟩, false))),
          keptSpecial C' (e (.inl (⟨k, hkl⟩, true)))) = s(a, b) := by
        cases bk
        · simp [e, φ, keptSpecial, ha, hb', Sym2.eq_swap]
        · simp [e, φ, keptSpecial, ha, hb']
      rw [hn]
      refine Subset.antisymm ?_ ?_
      · rintro w (⟨⟨j, rfl⟩, hw'⟩ | ⟨a', b', p, q, hp, hq, hpq, -, -, hap, hbq, rfl⟩)
        · have hjk : j ≠ k := by
            rintro rfl
            cases bk
            · exact hw' _ (Sym2.mem_mk_left _ _) hxS.2
            · exact hw' _ (Sym2.mem_mk_right _ _) hxS.2
          have hjl : j ≠ l := by
            rintro rfl
            cases bl
            · exact hw' _ (Sym2.mem_mk_left _ _) hyS.2
            · exact hw' _ (Sym2.mem_mk_right _ _) hyS.2
          exact ⟨⟨j, hjl⟩, by simp [e, φ, hjk, keptSpecial, NodalCurve.branch]⟩
        · refine ⟨⟨k, hkl⟩, hk'.trans ?_⟩
          rcases hkept' p hp (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩) with
              rfl | rfl <;>
            rcases hkept' q hq (mem_branchSet_iff.2 ⟨_, hbq, Sym2.mem_mk_right _ _⟩) with
              rfl | rfl
          · exact absurd rfl hpq
          · rw [eq_of_pairs hap hax, eq_of_pairs hbq hb]
          · rw [eq_of_pairs hap hb, eq_of_pairs hbq hax, Sym2.eq_swap]
          · exact absurd rfl hpq
      · rintro _ ⟨⟨j, hj⟩, rfl⟩
        by_cases hjk : j = k
        · subst hjk
          exact .inr ⟨a, b, _, _, hxS.2, hyS.2, hyx.symm, haP, hbP, hax, hb, hk'⟩
        refine .inl ⟨⟨j, by simp [e, φ, hjk, keptSpecial, NodalCurve.branch]⟩, fun p hp => ?_⟩
        rcases Sym2.mem_iff.1 hp with rfl | rfl
        · exact hin (.inl (⟨j, hj⟩, false))
        · exact hin (.inl (⟨j, hj⟩, true))
    · rcases hm m with ⟨hmP, hme⟩ | ⟨hmP, -⟩
      · exact hme
      · rcases hkept (.inr m) hmP with h1 | h1
        · exact absurd (hinj (a₂ := .inl (k, bk)) h1) Sum.inr_ne_inl
        · exact absurd (hinj (a₂ := .inl (l, bl)) h1) Sum.inr_ne_inl

/-- **Forgetting the last point tends to its value along smooth curves.** -/
theorem tendsto_forgetClass_nhdsWithin_smooth (h : 2 < 2 * g + n)
    (hopen : ∀ (C : StableNodalCurve g n)
      (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
      IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z →
      ∀ l : Filter (StableNodalCurve g n),
        (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z r ε D) →
        Tendsto StableNodalCurve.Moduli.mk l (𝓝 (StableNodalCurve.Moduli.mk C)))
    (x : StableNodalCurve.Moduli g (n + 1)) :
    Tendsto (forgetClass h)
      (𝓝[{y | ∃ C : StableNodalCurve g (n + 1), C.nodes = 0 ∧
        StableNodalCurve.Moduli.mk C = y}] x) (𝓝 (forgetClass h x)) := by
  classical
  obtain ⟨C', rfl⟩ := exists_mk_eq x
  obtain ⟨C, hst⟩ := exists_isStabilisation h C'
  rw [forgetClass_eq h hst]
  have hex : ∀ D' : StableNodalCurve g (n + 1), ∃ D : StableNodalCurve g n, D'.nodes = 0 →
      ∃ d : RiemannSurface.Biholomorph D.carrier D'.carrier,
        Sym2.map d.toEquiv '' D.nodePairs = D'.nodePairs ∧
        (∀ m, D'.mark (Fin.castSucc m) = d.toEquiv (D.mark m)) ∧ D'.IsStabilisation D :=
      fun D' => by
    by_cases hD : D'.nodes = 0
    · obtain ⟨D, d, hD0, hdm, hst⟩ := exists_forget_smooth h hD
      refine ⟨D, fun _ => ⟨biholSymm d, ?_, fun m => ?_, hst⟩⟩
      · rw [nodePairs_eq_empty hD0, nodePairs_eq_empty hD, image_empty]
      · change _ = d.toEquiv.symm (D.mark m)
        rw [hdm, d.toEquiv.symm_apply_apply]
    · exact ⟨C, fun h0 => absurd h0 hD⟩
  choose F hF using hex
  let L : Filter (StableNodalCurve g (n + 1)) :=
    comap StableNodalCurve.Moduli.mk (𝓝 (StableNodalCurve.Moduli.mk C')) ⊓ 𝓟 {D' | D'.nodes = 0}
  have hsm : ∀ᶠ D' : StableNodalCurve g (n + 1) in L, D'.nodes = 0 :=
    mem_inf_of_right (mem_principal_self _)
  have hdef := tendsto_mk_iff.1
    (show Tendsto (fun D' => StableNodalCurve.Moduli.mk D') L _ from
      tendsto_comap.mono_left inf_le_left)
  suffices hF' : Tendsto (fun D' => StableNodalCurve.Moduli.mk (F D')) L
      (𝓝 (StableNodalCurve.Moduli.mk C)) by
    refine Tendsto.mono_left (x := Filter.map StableNodalCurve.Moduli.mk L) ?_ ?_
    · rw [tendsto_map'_iff]
      refine hF'.congr' (hsm.mono fun D' hD' => ?_)
      obtain ⟨d, -, -, hd⟩ := hF D' hD'
      exact (forgetClass_eq h hd).symm
    · intro S hS
      obtain ⟨T, hT, T', hT', hST⟩ := mem_inf_iff.1 (mem_map.1 hS)
      obtain ⟨V, hV, hVT⟩ := mem_comap.1 hT
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨V, hV, ?_⟩
      rintro _ ⟨hy, D, hD, rfl⟩
      exact (show D ∈ StableNodalCurve.Moduli.mk ⁻¹' S from hST.symm ▸ ⟨hVT hy, hT' hD⟩ :)
  obtain ⟨i, hi, hi', ⟨his, hin, him⟩ | ⟨P, rfl, hg, hc, hr, hn, hm⟩⟩ := hst
  · -- nothing is contracted
    obtain ⟨e, he⟩ := exists_biholomorph_of_bijective hi hi' ⟨hi'.injective, his⟩
    refine tendsto_mk_iff.2 fun K ε hK hd hε => ?_
    have hd' : Disjoint (e.toEquiv '' K) C'.branchSet := by
      rw [branchSet_eq_image hin, he]
      exact (disjoint_image_iff hi'.injective).2 hd
    filter_upwards [hdef _ ε (hK.image e.mdifferentiable_toFun.continuous) hd' hε, hsm]
      with D' hD' hD0
    obtain ⟨d, hdp, hdm, -⟩ := hF D' hD0
    exact isDeformationWithin_of_sameNormalisation Fin.castSucc e (by rw [he, ← hin])
      (fun m => by rw [he, him]) d hdp hdm hD'
  · -- the sphere of the last mark is contracted
    have := C'.compactSpace
    obtain ⟨z, hz⟩ := exists_isCoordinateSystem
      (p := Sum.elim (toNodalCurve C').branch C'.mark)
      ((toNodalCurve C').injective_branch.sumElim C'.injective_mark
        fun p m hpm => C'.mark_ne_branch m p hpm.symm)
    obtain ⟨zC, hzC, hlim⟩ := exists_limit_coordinates h hi hi' hg hc hr hn hm hz
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ε > 0, ∀ᶠ D in map F L,
        IsNearlyWithin zC r ε D := by
      filter_upwards [hlim, Ioo_mem_nhdsGT (one_pos (α := ℝ))] with r hlim' hr01 ε hε
      have hK : IsCompact (core (fun s => z (Sum.map id Fin.castSucc s)) r) :=
        (isClosed_core fun s => ball_subset_closedBall.trans
          ((closedBall_subset_closedBall hr01.2.le).trans (hz.1 _).2.2.2)).isCompact
      have hKd : Disjoint (core (fun s => z (Sum.map id Fin.castSucc s)) r) C'.branchSet :=
        Set.disjoint_left.2 fun p hp hb => by
          obtain ⟨k, b, rfl⟩ := exists_branch_eq hb
          refine hp (.inl (k, b)) ⟨0, mem_ball_self hr01.1, ?_⟩
          change (z (.inl (k, b))).symm 0 = _
          rw [← (hz.1 (.inl (k, b))).2.2.1, (z (.inl (k, b))).left_inv (hz.1 (.inl (k, b))).2.1]
          rfl
      refine eventually_map.2 ?_
      filter_upwards [hdef _ ε hK hKd hε, hsm] with D' hD' hD0
      obtain ⟨d, hdp, hdm, -⟩ := hF D' hD0
      obtain ⟨f, hf⟩ := isNearlyWithin_forget d hdp hdm hz hr01.1 hr01.2.le hD'
      exact ⟨_, hlim' ε _ f hf⟩
    exact tendsto_map'_iff.1 (hopen C zC hzC _ (forall_isNearlyWithin_of_small hzC hsmall))

/-- **Forgetting the last point is continuous**, once the space below is regular, smooth curves
are dense above and curves nearly within a stable curve below converge to it. -/
theorem continuous_forgetClass (h : 2 < 2 * g + n)
    [RegularSpace (StableNodalCurve.Moduli g n)]
    (hdense : Dense {y | ∃ C : StableNodalCurve g (n + 1),
      C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = y})
    (hopen : ∀ (C : StableNodalCurve g n)
      (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
      IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z →
      ∀ l : Filter (StableNodalCurve g n),
        (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z r ε D) →
        Tendsto StableNodalCurve.Moduli.mk l (𝓝 (StableNodalCurve.Moduli.mk C))) :
    Continuous (forgetClass h) :=
  continuous_of_tendsto_nhdsWithin_dense hdense (tendsto_forgetClass_nhdsWithin_smooth h hopen)

end StableMappingClass.Moduli
