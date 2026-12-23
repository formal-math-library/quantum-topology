/-
Tangent families on the star strata.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph
import Canon.Lemmas.StableMappingClass.Recon.Detection.GluingSpan
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarGraph

/-!
# Tangent families on the star strata

The gluing map of a star stratum pulls a class of a tangent family back to a combination of its
classes at the vertices, so the pull-back vanishes when they vanish on the other vertices and on
the smooth curves of the centre.  For one edge to a centre with two points, a non-degenerate
capping reaches every class of the other vertex.

## Main results

* `StableMappingClass.Recon.pullback_starMap_eq_zero`.
* `StableMappingClass.Recon.exists_pullback_starMap_eq`.
-/

open Function Set DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate}
  {w : ∀ _g n : ℕ, (Fin n → V) → ℂ} {q₀ : ℕ}
  {Δ : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))}
  {g n : ℕ} {Γ : StableGraph g n} {q : Fin n}

omit [FiniteDimensional ℂ V] in
/-- A class of the centre which vanishes on the smooth curves vanishes on the stratum. -/
theorem pullback_starInclusion_centre
    {x : ComplexCohomology (M.space (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q)))}
    (hx : ComplexCohomology.pullback
      (smoothInclusion M (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q))) x = 0) :
    ComplexCohomology.pullback (starInclusion M Γ q) (ComplexCohomology.pullback
      (vertexProjection M Γ.genus Γ.valence (Γ.legVertex q)) x) = 0 := by
  let f : C(starDomain M Γ q, ((M.toModularGluingData.boundary (Γ.genus (Γ.legVertex q))
      (Γ.valence (Γ.legVertex q)))ᶜ : Set _)) :=
    ⟨fun y => ⟨y.1 (Γ.legVertex q), y.2⟩,
      ((continuous_apply _).comp continuous_subtype_val).subtype_mk _⟩
  rw [singularCohomologyRingMap_map, show (vertexProjection M Γ.genus Γ.valence
      (Γ.legVertex q)).comp (starInclusion M Γ q) = (smoothInclusion M _ _).comp f from rfl,
    ← singularCohomologyRingMap_map, hx, map_zero]

/-- **Vanishing on a star stratum.**  Classes which vanish at the other vertices and on the smooth
curves of the centre pull back to zero. -/
theorem pullback_starMap_eq_zero (hM : M.IsDeligneMumford) (hD : IsTangentFamily η hη w q₀ Δ)
    (hrest : ∀ v, v ≠ Γ.legVertex q → ∀ u, Δ (Γ.genus v) (Γ.valence v) u = 0)
    (hcentre : ∀ u, ComplexCohomology.pullback
      (smoothInclusion M (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q))) (Δ _ _ u) = 0)
    (u : Fin n → V) : ComplexCohomology.pullback (starMap M Γ q) (Δ g n u) = 0 := by
  obtain ⟨e, hrel, hsep, hnonsep, hglue, -⟩ := hM
  have hmem := pullback_mem_vertexClasses hrel hsep hnonsep hD (isGluingPattern_graph Γ)
    (G := M.glueGraph Γ) (fun Cs C hC => hglue g n Γ Cs C _ (slot_graphLeg Γ) hC)
    (by have := q.2; omega) Γ.two_lt_valence u
  rw [starMap, ← singularCohomologyRingMap_map]
  refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker
    (ComplexCohomology.pullback (starInclusion M Γ q)).toLinearMap)).2 ?_ hmem)
  rintro _ ⟨⟨v, u'⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  by_cases hv : v = Γ.legVertex q
  · subst hv
    exact pullback_starInclusion_centre (hcentre u')
  · show ComplexCohomology.pullback (starInclusion M Γ q) (ComplexCohomology.pullback
      (vertexProjection M Γ.genus Γ.valence v) (Δ (Γ.genus v) (Γ.valence v) u')) = 0
    rw [hrest v hv, map_zero, map_zero]

omit [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] in
/-- The capping numbers of a centre with two points. -/
theorem capping_congr (G : ℕ) {m : ℕ} (hm : m = 1) (e x : V) :
    w G (m + 1) (Fin.snoc (fun _ => e) x) = w G 2 ![e, x] := by
  subst hm
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The one-edge formula**: every class of the other vertex is the pull-back of a class of the
family, up to what vanishes on the smooth curves of the centre. -/
theorem exists_pullback_starMap_eq (hM : M.IsDeligneMumford) (hD : IsTangentFamily η hη w q₀ Δ)
    (hcap : IsCappingNondegenerate η hη w) (hV : Γ.numVertices = 2) (hE : Γ.numEdges = 1)
    {v : Fin Γ.numVertices} (hv : v ≠ Γ.legVertex q) (hG : 1 ≤ Γ.genus (Γ.legVertex q))
    (hval : Γ.valence (Γ.legVertex q) = 2)
    (hcentre : ∀ u, ComplexCohomology.pullback
      (smoothInclusion M (Γ.genus (Γ.legVertex q)) (Γ.valence (Γ.legVertex q))) (Δ _ _ u) = 0)
    (u' : Fin (Γ.valence v) → V) :
    ∃ u, ComplexCohomology.pullback (starMap M Γ q) (Δ g n u) =
      ComplexCohomology.pullback (starProjection M Γ q v) (Δ _ _ u') := by
  classical
  obtain ⟨e, hrel, hsep, -, hglue, -⟩ := hM
  set c := Γ.legVertex q
  let β₀ : Bool ≃ Fin Γ.numVertices := Equiv.ofBijective (fun x => bif x then c else v)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => by
        cases x <;> cases y <;>
          first | rfl | exact absurd h hv | exact absurd h.symm hv,
      by rw [Fintype.card_bool, Fintype.card_fin, hV]⟩)
  let k : Fin Γ.numEdges := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := (bijective_slot Γ).2 (Sum.inr (k, false))
  obtain ⟨b, hb⟩ := (bijective_slot Γ).2 (Sum.inr (k, true))
  have hJ : graphJoins Γ = {s(a, b)} := Subset.antisymm
    (by
      rintro _ ⟨k', a', b', ha', hb', rfl⟩
      obtain rfl : k' = k := Fin.ext (by omega)
      rw [(bijective_slot Γ).1 (ha'.trans ha.symm), (bijective_slot Γ).1 (hb'.trans hb.symm)]
      rfl)
    (by rintro _ rfl; exact ⟨k, a, b, ha, hb, rfl⟩)
  have hpat := isGluingPattern_graph Γ
  have hglue' : GluesAlong e (M.glueGraph Γ) (graphJoins Γ) (graphLeg Γ) :=
    fun Cs C hC => hglue g n Γ Cs C _ (slot_graphLeg Γ) hC
  -- the edge joins the other vertex to the centre
  have hend : ∀ x, ∃ i, (⟨β₀ x, i⟩ : Σ v, Fin (Γ.valence v)) ∈ s(a, b) := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y, β₀ x ≠ β₀ y := ⟨!x, β₀.injective.ne (by cases x <;> simp)⟩
    obtain ⟨k', s, hk⟩ := exists_endVertex_eq Γ hy
    obtain rfl : k' = k := Fin.ext (by omega)
    cases s
    · have : a.1 = β₀ x := by
        rw [← slotVertex_slot Γ a.1 a.2, show Γ.slot a.1 a.2 = _ from ha]
        exact hk
      obtain ⟨a₁, a₂⟩ := a
      obtain rfl : a₁ = β₀ x := this
      exact ⟨a₂, Sym2.mem_mk_left _ _⟩
    · have : b.1 = β₀ x := by
        rw [← slotVertex_slot Γ b.1 b.2, show Γ.slot b.1 b.2 = _ from hb]
        exact hk
      obtain ⟨b₁, b₂⟩ := b
      obtain rfl : b₁ = β₀ x := this
      exact ⟨b₂, Sym2.mem_mk_right _ _⟩
  choose p hp using hend
  rw [hJ, (Sym2.mem_and_mem_iff fun h => Bool.false_ne_true
      (β₀.injective (congrArg Sigma.fst h))).1 ⟨hp false, hp true⟩] at hpat hglue'
  obtain ⟨m, h', σ, τ, hf⟩ :=
    exists_pullback_edge hrel hsep hD β₀ hpat hglue' Γ.two_lt_valence
  have hm : m true = 1 := by
    have := Fintype.card_congr (τ true)
    rw [Fintype.card_fin, Fintype.card_fin] at this
    rw [show β₀ true = c from rfl, hval] at this
    omega
  let r := Module.finrank ℂ V
  let bas : Module.Basis (Fin r) ℂ V := Module.finBasis ℂ V
  let u₁ : Fin (m false + 1) → V := u' ∘ (τ false).symm
  obtain ⟨z, hz⟩ := hcap (Γ.genus c) (u₁ (Fin.last _)) r bas hG
  let u₀ : Fin n → V := fun j => Sum.elim (u₁ ∘ Fin.castSucc) (fun _ => z)
    (finSumFinEquiv.symm (Fin.cast h'.symm j))
  refine ⟨u₀ ∘ σ.symm, ?_⟩
  have h1 : (fun a => u₀ (Fin.cast h' (Fin.castAdd (m true) a))) = u₁ ∘ Fin.castSucc :=
    funext fun a => by simp [u₀]
  have h2 : (fun a => u₀ (Fin.cast h' (Fin.natAdd (m false) a))) = fun _ => z :=
    funext fun a => by simp [u₀]
  let L := ((Δ (Γ.genus v) (Γ.valence v)).domDomCongr (τ false)).curryRight (u₁ ∘ Fin.castSucc)
  have hsnoc : L (u₁ (Fin.last _)) = Δ (Γ.genus v) (Γ.valence v) u' := by
    show Δ _ _ ((Fin.snoc (Fin.init u₁) (u₁ (Fin.last _)) : Fin (m false + 1) → V) ∘ τ false) = _
    rw [Fin.snoc_init_self]
    exact congrArg _ (funext fun i => congrArg u' ((τ false).symm_apply_apply i))
  rw [starMap, ← singularCohomologyRingMap_map, hf r bas u₀, map_sum, h1, h2, ← hsnoc, ← hz,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, map_smul, capping_congr (w := w) _ hm]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · rw [singularCohomologyRingMap_map, map_smul]
    rfl
  · exact (congrArg _ (pullback_starInclusion_centre (hcentre _))).trans (smul_zero _)

end StableMappingClass.Recon
