/-
Homotopy invariance and additivity of the classes of discs and spheres.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscSimplex
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.SimplexClass

/-!
# The class of a disc with boundary on a subset

For maps of the closed disc which are continuous there and send the circle into `L`, the class
depends only on the values on the disc and on the homotopy class through such maps.  The class of
a sphere depends only on its homotopy class, and that of a sphere which is `p` outside the open
unit disc is read on the disc, whether `p` lies in `L` or not.

## Main results

* `JHolomorphic.discClass_eq_of_homotopy`: homotopic discs have one class.
* `JHolomorphic.discClass_eq_of_connectingMap`: close discs have one class.
* `JHolomorphic.exists_triangle_cover`: chains of maps agreeing on an open cover of the disc.
* `JHolomorphic.sphereClass_eq_of_homotopy`, `JHolomorphic.map_sphereClass_eq`: spheres.
-/

open Set Metric Filter Topology AlgebraicTopology SingularSubdivision CategoryTheory
open scoped unitInterval

noncomputable section

universe u

namespace JHolomorphic

variable {M : Type u} [TopologicalSpace M] {L : Set M} {u v w : ℂ → M}

/-- The part of the triangle that goes onto the circle. -/
def triangleBoundary : Set (Splx 2) := {t | ‖discSimplex t‖ = 1}

/-- The faces go onto the circle. -/
theorem range_face_subset_triangleBoundary (i : Fin 3) :
    range (face 1 i) ⊆ triangleBoundary := by
  rintro _ ⟨s, rfl⟩
  exact norm_discSimplex_face i s

/-- A map of the disc as a singular simplex. -/
def toSimplex (u : ℂ → M) (hu : ContinuousOn u (closedBall 0 1)) : C(Splx 2, M) :=
  ⟨fun t => u (discSimplex t),
    hu.comp_continuous continuous_discSimplex discSimplex_mem_closedBall⟩

/-- The simplex of a map with boundary in `L` sends the boundary of the triangle into `L`. -/
theorem mapsTo_toSimplex (hu : ContinuousOn u (closedBall 0 1)) (hb : MapsTo u (sphere 0 1) L) :
    MapsTo (toSimplex u hu) triangleBoundary L :=
  fun _ ht => hb (mem_sphere_zero_iff_norm.2 ht)

/-- Simplices that send the boundary of the triangle into `L` have boundary in `L`. -/
theorem range_subset_of_boundary {g : C(Splx 2, M)} (hg : MapsTo g triangleBoundary L) :
    ∀ τ ∈ (sbdry M 1 (Finsupp.single g 1)).support, range τ ⊆ L :=
  range_subset_of_mem_support_sbdry_single fun i => by
    rintro _ ⟨s, rfl⟩
    exact hg (range_face_subset_triangleBoundary i (mem_range_self s))

/-- The class of a disc is the class of the chain of its simplex. -/
theorem discClass_eq_relativeClass (hu : ContinuousOn u (closedBall 0 1))
    (hb : MapsTo u (sphere 0 1) L) :
    discClass L u = relativeClass L (Finsupp.single (toSimplex u hu) 1) := by
  rw [relativeClass_single, discClass,
    dif_pos ⟨hu.comp_continuous continuous_discSimplex discSimplex_mem_closedBall, hb⟩]
  rfl

/-- Chains with boundary in `L` which differ by a boundary and a chain in `L` have one class. -/
theorem relativeClass_eq_of_sub {z z' : SChain M 2}
    (hz : ∀ τ ∈ (sbdry M 1 z).support, range τ ⊆ L)
    (hz' : ∀ τ ∈ (sbdry M 1 z').support, range τ ⊆ L) {b : SChain M 3} {e : SChain M 2}
    (h : z - z' = sbdry M 2 b + e) (he : ∀ τ ∈ e.support, range τ ⊆ L) :
    relativeClass L z = relativeClass L z' := by
  rw [← sub_eq_zero, ← relativeClass_sub _ _ hz hz']
  refine (relativeClass_eq_zero_iff _ ?_).2 ⟨b, e, h, he⟩
  rw [map_sub]
  exact range_subset_of_mem_support_sub hz hz'

/-- **Homotopy invariance.**  Discs joined by a homotopy of discs with boundary in `L` have the
same class. -/
theorem discClass_eq_of_homotopy {H : I → ℂ → M}
    (hH : ContinuousOn (fun p : I × ℂ => H p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hHL : ∀ s, MapsTo (H s) (sphere 0 1) L) (h0 : EqOn (H 0) u (closedBall 0 1))
    (h1 : EqOn (H 1) v (closedBall 0 1)) : discClass L u = discClass L v := by
  have hs : ∀ s, ContinuousOn (H s) (closedBall 0 1) := fun s =>
    hH.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨mem_univ _, hz⟩
  have hu := (hs 0).congr h0.symm
  have hv := (hs 1).congr h1.symm
  have hub : MapsTo u (sphere 0 1) L := fun z hz => h0 (sphere_subset_closedBall hz) ▸ hHL 0 hz
  have hvb : MapsTo v (sphere 0 1) L := fun z hz => h1 (sphere_subset_closedBall hz) ▸ hHL 1 hz
  let G : C(Splx 2 × I, M) := ⟨fun p => H p.2 (discSimplex p.1),
    hH.comp_continuous (continuous_snd.prodMk (continuous_discSimplex.comp continuous_fst))
      fun p => ⟨mem_univ _, discSimplex_mem_closedBall _⟩⟩
  let U₀ := toSimplex u hu
  let K : C(Splx 2 × I, M) := U₀.comp ContinuousMap.fst
  obtain ⟨b, e, hbe, he⟩ := exists_eq_sbdry_add_of_homotopy (L := L)
    range_face_subset_triangleBoundary G K
    (Or.inr ⟨fun p hp => hHL p.2 (mem_sphere_zero_iff_norm.2 hp.1),
      fun p hp => mapsTo_toSimplex hu hub hp.1⟩)
    (H₀ := U₀) (H₁ := toSimplex v hv) (K₀ := U₀) (K₁ := U₀)
    (fun x => h0 (discSimplex_mem_closedBall x)) (fun x => h1 (discSimplex_mem_closedBall x))
    (fun _ => rfl) (fun _ => rfl)
  rw [sub_self, sub_zero] at hbe
  rw [discClass_eq_relativeClass hu hub, discClass_eq_relativeClass hv hvb]
  exact (relativeClass_eq_of_sub (range_subset_of_boundary (mapsTo_toSimplex hv hvb))
    (range_subset_of_boundary (mapsTo_toSimplex hu hub)) hbe he).symm

/-- A disc with all its values in `L` has class zero. -/
theorem discClass_eq_zero (hu : ContinuousOn u (closedBall 0 1))
    (h : MapsTo u (closedBall 0 1) L) : discClass L u = 0 := by
  rw [discClass_eq_relativeClass hu (h.mono_left sphere_subset_closedBall),
    relativeClass_eq_zero_iff _ (range_subset_of_boundary
      (mapsTo_toSimplex hu (h.mono_left sphere_subset_closedBall)))]
  refine ⟨0, Finsupp.single (toSimplex u hu) 1, by rw [map_zero, zero_add], fun τ hτ => ?_⟩
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)]
  rintro _ ⟨t, rfl⟩
  exact h (discSimplex_mem_closedBall t)

/-- **Close discs have one class.**  Given paths that join nearby points and keep `L`, two discs
whose values are everywhere near to each other have the same class. -/
theorem discClass_eq_of_connectingMap {V : Set (M × M)} {Γ : M × M → I → M}
    (hΓ : ContinuousOn (fun p : (M × M) × I => Γ p.1 p.2) (V ×ˢ univ))
    (h0 : ∀ p, Γ p 0 = p.1) (h1 : ∀ p, Γ p 1 = p.2)
    (hΓL : ∀ p ∈ V, p.1 ∈ L → p.2 ∈ L → ∀ t, Γ p t ∈ L)
    (hu : ContinuousOn u (closedBall 0 1)) (hub : MapsTo u (sphere 0 1) L)
    (hv : ContinuousOn v (closedBall 0 1)) (hvb : MapsTo v (sphere 0 1) L)
    (hV : ∀ z ∈ closedBall (0 : ℂ) 1, (u z, v z) ∈ V) : discClass L u = discClass L v := by
  refine discClass_eq_of_homotopy (H := fun s z => Γ (u z, v z) s) ?_
    (fun s z hz => hΓL _ (hV z (sphere_subset_closedBall hz)) (hub hz) (hvb hz) s)
    (fun z _ => h0 _) fun z _ => h1 _
  exact hΓ.comp (((hu.comp continuousOn_snd fun _ hp => hp.2).prodMk
    (hv.comp continuousOn_snd fun _ hp => hp.2)).prodMk continuousOn_fst)
    fun p hp => ⟨hV p.2 hp.2, mem_univ _⟩

variable {p : M} {U₀ U₁ : Set ℂ}

/-- The open sets of the triangle over two open sets covering the disc. -/
theorem exists_triangle_cover (h₀ : IsOpen U₀) (h₁ : IsOpen U₁)
    (hcover : closedBall (0 : ℂ) 1 ⊆ U₀ ∪ U₁) {f₀ f₁ g₀ g₁ : C(Splx 2, M)}
    (hU₀ : EqOn f₀ g₀ (discSimplex ⁻¹' U₀) ∧ EqOn f₁ g₁ (discSimplex ⁻¹' U₀))
    (hU₁ : EqOn f₀ g₁ (discSimplex ⁻¹' U₁) ∧ EqOn f₁ g₀ (discSimplex ⁻¹' U₁))
    (hbd : (EqOn f₀ g₀ triangleBoundary ∧ EqOn f₁ g₁ triangleBoundary) ∨
      (MapsTo f₀ triangleBoundary L ∧ MapsTo f₁ triangleBoundary L ∧
        MapsTo g₀ triangleBoundary L ∧ MapsTo g₁ triangleBoundary L)) :
    ∃ (b : SChain M 3) (e : SChain M 2),
      Finsupp.single f₀ 1 + Finsupp.single f₁ 1 - (Finsupp.single g₀ 1 + Finsupp.single g₁ 1) =
        sbdry M 2 b + e ∧ ∀ τ ∈ e.support, range τ ⊆ L :=
  exists_eq_sbdry_add_of_cover range_face_subset_triangleBoundary hbd
    (𝒰 := {discSimplex ⁻¹' U₀, discSimplex ⁻¹' U₁})
    (by rintro U (rfl | rfl)
        exacts [h₀.preimage continuous_discSimplex, h₁.preimage continuous_discSimplex])
    (by
      rw [sUnion_insert, sUnion_singleton]
      exact eq_univ_of_forall fun t => hcover (discSimplex_mem_closedBall t))
    (by rintro U (rfl | rfl)
        exacts [Or.inl hU₀, Or.inr hU₁])

/-- The simplex that runs once over the sphere. -/
theorem continuous_discCollapse_discSimplex : Continuous fun t => discCollapse (discSimplex t) := by
  simpa only [Function.comp_def, collapseAt_one] using continuousOn_collapseAt.comp_continuous
    (continuous_const.prodMk continuous_discSimplex : Continuous fun t => ((1 : ℝ), discSimplex t))
    fun t => ⟨⟨zero_le_one, le_rfl⟩, discSimplex_mem_closedBall t⟩

/-- A continuous map of the sphere as a singular simplex. -/
def sphereToSimplex (S : OnePoint ℂ → M) (hS : Continuous S) : C(Splx 2, M) :=
  ⟨fun t => S (discCollapse (discSimplex t)), hS.comp continuous_discCollapse_discSimplex⟩

/-- The class of a sphere is the class of its simplex less the constant one at infinity. -/
theorem sphereClass_eq_relativeClass {S : OnePoint ℂ → M} (hS : Continuous S) :
    sphereClass S = relativeClass (∅ : Set M)
      (Finsupp.single (sphereToSimplex S hS) 1 -
        Finsupp.single (ContinuousMap.const (Splx 2) (S OnePoint.infty)) 1) := by
  unfold sphereClass relativeClass
  refine (dif_pos (hS.comp continuous_discCollapse_discSimplex)).trans ?_
  rw [map_sub (univChain M 2), univChain_single, univChain_single]
  rfl

/-- A map of the triangle that is the constant on its boundary gives a cycle with the constant. -/
theorem sbdry_single_sub_const {g : C(Splx 2, M)} {q : M}
    (hg : ∀ t ∈ triangleBoundary, g t = q) :
    sbdry M 1 (Finsupp.single g 1 - Finsupp.single (ContinuousMap.const (Splx 2) q) 1) = 0 := by
  rw [map_sub, sbdry_single, sbdry_single, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show g.comp (face 1 i) = (ContinuousMap.const (Splx 2) q).comp (face 1 i) from
      ContinuousMap.ext fun s => hg _ (range_face_subset_triangleBoundary i (mem_range_self s))]

/-- The simplex of a sphere is constant on the boundary of the triangle. -/
theorem sphereToSimplex_of_mem_triangleBoundary {S : OnePoint ℂ → M} (hS : Continuous S)
    {t : Splx 2} (ht : t ∈ triangleBoundary) : sphereToSimplex S hS t = S OnePoint.infty :=
  congrArg S (if_neg (not_lt.2 (le_of_eq (Eq.symm ht))))

/-- **Homotopic spheres** have the same class. -/
theorem sphereClass_eq_of_homotopy {H : I → OnePoint ℂ → M}
    (hH : Continuous fun x : I × OnePoint ℂ => H x.1 x.2) :
    sphereClass (H 0) = sphereClass (H 1) := by
  have hs : ∀ s, Continuous (H s) := fun s => hH.comp (continuous_const.prodMk continuous_id)
  let G : C(Splx 2 × I, M) := ⟨fun x => H x.2 (discCollapse (discSimplex x.1)),
    hH.comp (continuous_snd.prodMk (continuous_discCollapse_discSimplex.comp continuous_fst))⟩
  let K : C(Splx 2 × I, M) := ⟨fun x => H x.2 OnePoint.infty,
    hH.comp (continuous_snd.prodMk continuous_const)⟩
  obtain ⟨b, e, hbe, he⟩ := exists_eq_sbdry_add_of_homotopy (L := (∅ : Set M))
    range_face_subset_triangleBoundary G K
    (Or.inl fun x hx => sphereToSimplex_of_mem_triangleBoundary (hs x.2) hx.1)
    (H₀ := sphereToSimplex (H 0) (hs 0)) (H₁ := sphereToSimplex (H 1) (hs 1))
    (K₀ := ContinuousMap.const (Splx 2) (H 0 OnePoint.infty))
    (K₁ := ContinuousMap.const (Splx 2) (H 1 OnePoint.infty))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hbd : ∀ s, sbdry M 1 (Finsupp.single (sphereToSimplex (H s) (hs s)) 1 -
      Finsupp.single (ContinuousMap.const (Splx 2) (H s OnePoint.infty)) 1) = 0 := fun s =>
    sbdry_single_sub_const fun _ ht => sphereToSimplex_of_mem_triangleBoundary (hs s) ht
  rw [sphereClass_eq_relativeClass (hs 0), sphereClass_eq_relativeClass (hs 1)]
  exact (relativeClass_eq_of_sub (by rw [hbd 1]; simp) (by rw [hbd 0]; simp) hbe he).symm

/-- The image in the pair of the class of a sphere that is `p` outside the open unit disc is the
class of the difference of the two simplices of its restriction and of `p`. -/
theorem map_sphereClass_eq {S : OnePoint ℂ → M} (hS : Continuous S)
    (hout : ∀ z : ℂ, 1 ≤ ‖z‖ → S z = p) (hinf : S OnePoint.infty = p)
    (hc : ContinuousOn (fun z : ℂ => S z) (closedBall 0 1)) :
    (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ ∅) (subset_univ L)
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass S) =
      relativeClass L
        (Finsupp.single (toSimplex (fun z : ℂ => S z) hc) 1 -
          Finsupp.single (ContinuousMap.const (Splx 2) p) 1) := by
  let G : C(Splx 2 × I, M) := ⟨fun x => S (collapseAt x.2 (discSimplex x.1)),
    hS.comp (continuousOn_collapseAt.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_discSimplex.comp continuous_fst))
      fun x => ⟨x.2.2, discSimplex_mem_closedBall _⟩)⟩
  let K : C(Splx 2 × I, M) := ContinuousMap.const _ p
  have hG : ∀ (x : Splx 2) (s : I), ‖discSimplex x‖ = 1 → G (x, s) = p := by
    intro x s hx
    show S (collapseAt _ _) = p
    rcases collapseAt_of_norm_eq_one s.2.1 hx with h | ⟨w, hw, h⟩
    · rw [h, hinf]
    · rw [h, hout w hw]
  let P : C(Splx 2, M) := ContinuousMap.const _ p
  obtain ⟨b, e, hbe, he⟩ := exists_eq_sbdry_add_of_homotopy (L := L)
    range_face_subset_triangleBoundary G K (Or.inl fun x hx => hG x.1 x.2 hx.1)
    (H₀ := toSimplex (fun z : ℂ => S z) hc) (H₁ := sphereToSimplex S hS) (K₀ := P) (K₁ := P)
    (fun x => by show S (collapseAt 0 _) = S _; rw [collapseAt_zero])
    (fun x => by show S (collapseAt 1 _) = S _; rw [collapseAt_one])
    (fun _ => rfl) (fun _ => rfl)
  have hT := sbdry_single_sub_const (g := sphereToSimplex S hS) (q := p) fun _ ht =>
    (sphereToSimplex_of_mem_triangleBoundary hS ht).trans hinf
  have h0 := sbdry_single_sub_const (g := toSimplex (fun z : ℂ => S z) hc) (q := p) fun t ht =>
    hout _ (le_of_eq (Eq.symm ht))
  rw [sphereClass_eq_relativeClass hS, hinf]
  refine (map_id_relativeClass (empty_subset L) _ ?_).trans ?_
  · rw [hT]; simp
  · exact relativeClass_eq_of_sub (by rw [hT]; simp) (by rw [h0]; simp) hbe he

end JHolomorphic
