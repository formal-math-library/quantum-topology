/-
The localized skein algebra of a triangulated marked surface as an Ore localisation.
-/
import Canon.Bridge.Proofs.MullerSkein.EdgeClass
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Bridge.Proofs.MullerSkein.Model
import Canon.Bridge.Proofs.MullerSkein.Transport
import Canon.Bridge.Proofs.Skein.MullerTransport.BoundaryEdgeNormal
import Canon.Lemmas.Links3.Proofs.Skein.LocalizedSkein
import Canon.Lemmas.RingTheory.OreSubalgebra
import Canon.Lemmas.Skein.MullerTransport.BoundaryCurve
import Canon.Skein.MarkedSurface

/-!
# The localized skein algebra is the Ore localisation at the boundary arcs

Muller's boundary arcs are the simple arcs of a marked surface that are homotopic to an arc in the
boundary. In a triangulated marked surface they are the boundary edges of the triangulation, and
their classes are normal in the skein algebra. So their products form an Ore set, and the two
descriptions of the localized skein algebra in the library, `Skein.MullerSkein.IsLocalizedAlgebra`
inside a skew field of fractions and `Skein.MullerSkein.localizedSkeinAlgebra` by generators and
relations, are both the Ore localisation of the skein algebra at these products.

## Main results

* `Skein.MullerSkein.isLocalizedAlgebra_iff_exists_oreLocalization`;
* `Skein.MullerSkein.exists_oreLocalization_algEquiv_localizedSkeinAlgebra`.
-/

noncomputable section

open Set OreLocalization
open scoped Manifold ContDiff

namespace Skein.MullerSkein

open _root_.Canon.MarkedSurface Published3.Links.LocalizedSkein

section Algebra

variable {R A K : Type*} [CommRing R] [Ring A] [Algebra R A] {B C : Set A}

/-- Inverting the multiples of elements by units of the ground ring inverts the elements. -/
theorem IsLocalizedAlgebra.adjoinInv_le_of_smul [DivisionRing K] [Algebra R K] (φ : A →ₐ[R] K)
    (h : ∀ x ∈ B, ∃ u : Rˣ, ∃ y ∈ C, x = (u : R) • y) : adjoinInv φ B ≤ adjoinInv φ C := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨a, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  · obtain ⟨u, y, hy, rfl⟩ := h x hx
    have hu : (φ ((u : R) • y))⁻¹ = ((u⁻¹ : Rˣ) : R) • (φ y)⁻¹ := by
      rcases eq_or_ne (φ y) 0 with h0 | h0
      · simp [map_smul, h0]
      · refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [map_smul, smul_mul_smul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
          inv_mul_cancel₀ h0]
    have hm : (φ y)⁻¹ ∈ adjoinInv φ C := Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    exact Eq.subst (motive := (· ∈ adjoinInv φ C)) hu.symm (Subalgebra.smul_mem _ hm _)

/-- Where the products of some elements form an Ore set, the universal algebra in which they are
units is the Ore localisation. -/
theorem exists_algEquiv_localizationHom (B : Set A) [OreSet (Submonoid.closure B)] :
    ∃ Θ : OreLocalization (Submonoid.closure B) A ≃ₐ[R] RingQuot (LocalizationRel (R := R) B),
      ∀ a, Θ (a /ₒ 1) = localizationHom B a := by
  let f : A →ₐ[R] OreLocalization (Submonoid.closure B) A :=
    { numeratorRingHom with commutes' := fun _ => rfl }
  obtain ⟨g, hg⟩ := exists_extension (s := B) f fun b hb =>
    numerator_isUnit ⟨b, Submonoid.subset_closure hb⟩
  have hu : ∀ s : Submonoid.closure B, IsUnit (localizationHom (R := R) B (s : A)) := by
    rintro ⟨s, hs⟩
    induction hs using Submonoid.closure_induction with
    | mem b hb => exact isUnit_localizationHom hb
    | one => simp
    | mul x y _ _ hx hy => simpa using hx.mul hy
  let h : OreLocalization (Submonoid.closure B) A →+* RingQuot (LocalizationRel (R := R) B) :=
    universalHom (localizationHom (R := R) B).toRingHom
      (Units.liftRight (((localizationHom (R := R) B : A →* _)).comp (Submonoid.closure B).subtype)
        (fun s => (hu s).unit) fun _ => rfl) fun _ => rfl
  have hh : ∀ a, h (a /ₒ 1) = localizationHom B a := fun a => universalHom_commutes _ _ _
  let H : OreLocalization (Submonoid.closure B) A →ₐ[R] RingQuot (LocalizationRel (R := R) B) :=
    { h with commutes' := fun r => (hh _).trans (AlgHom.commutes _ r) }
  refine ⟨AlgEquiv.ofAlgHom H g (extension_ext fun a => ?_)
    (AlgHom.ext fun z => ?_), hh⟩
  · exact (congrArg H (hg a)).trans (hh a)
  · have hn : ∀ a, g (H (a /ₒ 1)) = a /ₒ 1 := fun a => (congrArg g (hh a)).trans (hg a)
    induction z with
    | _ r s =>
      refine (numerator_isUnit s).mul_left_cancel ?_
      rw [numeratorHom_apply, AlgHom.comp_apply, AlgHom.id_apply, OreLocalization.mul_cancel,
        ← hn s, ← map_mul, ← map_mul, OreLocalization.mul_cancel, hn]

end Algebra

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
  (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} {Δ : Surface.IdealTriangulation U F E}
  (hΔ : IsTriangulation MS.orientation Δ) {R : Type*} [CommRing R] (v : Rˣ)

include hΔ in
/-- **The boundary arcs of a triangulated marked surface are the boundary edges of the
triangulation**: up to powers of `v`, which depend on the heights of the ends, the classes of the
one are those of the other. These classes are normal in the skein algebra and can be cancelled. -/
theorem exists_smul_boundaryEdge :
    (∀ x ∈ boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2), ∃ u : Rˣ,
      ∃ y ∈ {y | ∃ e, Δ.IsBoundaryEdge e ∧ IsEdgeClass MS.orientation v Δ e y}, x = (u : R) • y) ∧
    ∀ y ∈ {y | ∃ e, Δ.IsBoundaryEdge e ∧ IsEdgeClass MS.orientation v Δ e y},
      (∃ u : Rˣ, ∃ x ∈ boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2),
        y = (u : R) • x) ∧
      (∀ a, ∃ a', y * a = a' * y) ∧ ∀ a b, a * y = b * y → a = b := by
  classical
  have := Δ.finite_faces
  have := Δ.finite_edges
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  obtain ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, -, hside₀, hface₀⟩ :=
    exists_model_triangulation MS.orientation MS.finite MS.subset_boundary Δ
  have hΔ₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside₀ hface₀).2 hΔ
  obtain ⟨o', ho', hs⟩ := hΔ₀.2.2.2.1
  obtain ⟨T₂, eE, eF, hside, hface, -⟩ := Δ₀.exists_other ho' hs
  obtain ⟨ψ, hψ, hval⟩ := T₂.exists_bijective_algHom_liftValue hM v
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  obtain ⟨hid, hid'⟩ : IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id ∧
      IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) id := by
    rw [hc, and_self_iff]
    exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  let μ := map hj R (v ^ 2)
  let χ := μ.comp ((map hid R (v ^ 2)).comp ψ)
  have hid₂ : Function.Bijective (map hid R (v ^ 2)) :=
    ⟨Function.LeftInverse.injective (map_leftInverse hid hid' (fun _ => rfl) _),
      Function.RightInverse.surjective (map_leftInverse hid' hid (fun _ => rfl) _)⟩
  have hμ : Function.Bijective μ :=
    ⟨Function.LeftInverse.injective (map_leftInverse hj hinv Φ.symm_apply_apply (v ^ 2)),
      Function.RightInverse.surjective (map_leftInverse hinv hj Φ.apply_symm_apply (v ^ 2))⟩
  have hχ : Function.Bijective χ := hμ.comp (hid₂.comp hψ)
  -- the class of an edge is the image of the class of its links
  have hedge : ∀ i L, T₂.IsEdgeLink i L → ∀ y, IsEdgeClass MS.orientation v Δ (eE i) y ↔
      y = χ (MullerAlgebra.mk R v L) := fun i L hL y => by
    obtain ⟨x, rfl⟩ := hμ.2 y
    rw [isEdgeClass_map_iff Φ hj hinv ho himg hside₀ hface₀,
      T₂.isEdgeClass_iff_of_forall_exists Δ₀ eE hM hΔ₀ ((map hid R (v ^ 2)).comp ψ)
        (fun i x hx => by
          obtain ⟨L, hL, hxL⟩ := Δ₀.exists_isEdgeLink_of_isEdgeClass hM ho' hs eE eF hside hface
            (hasLiftExchange hM v) hid (fun _ => rfl) hx
          exact ⟨L, hL, by rw [hxL, AlgHom.comp_apply, hval]⟩) hL x]
    exact hμ.1.eq_iff.symm
  have hbd : ∀ i, T₂.gluing.IsBoundaryEdge i ↔ Δ.IsBoundaryEdge (eE i) :=
    T₂.gluing.isBoundaryEdge_iff_existsUnique eE eF fun f k =>
      (hside f k).trans (congrFun (congrFun hside₀ _) _)
  -- the classes of the boundary curves
  have hbΦ : ∀ x ∈ (𝓡∂ 2).boundary M.carrier, Φ x ∈ (𝓡∂ 2).boundary S := fun x hx =>
    (IsLocalDiffeomorph.preimage_boundary (by simp) Φ.isLocalDiffeomorph).ge hx
  have hbΦ' : ∀ x ∈ (𝓡∂ 2).boundary S, Φ.symm x ∈ (𝓡∂ 2).boundary M.carrier :=
    fun x hx => (IsLocalDiffeomorph.preimage_boundary (by simp) Φ.symm.isLocalDiffeomorph).ge hx
  have hB : ∀ x ∈ boundaryCurveClasses (Manifold.Orientation.ofOther M.orientation)
      (M.marked : Set M.carrier) R (v ^ 2),
      μ (map hid R (v ^ 2) x) ∈ boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2) :=
    fun x hx => map_mem_boundaryCurveClasses Φ.toHomeomorph hj hinv hbΦ
      (map_mem_boundaryCurveClasses (Homeomorph.refl _) hid hid' (fun _ h => h) hx)
  have hB' : ∀ y ∈ boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2),
      ∃ x ∈ boundaryCurveClasses (Manifold.Orientation.ofOther M.orientation)
      (M.marked : Set M.carrier) R (v ^ 2),
        μ (map hid R (v ^ 2) x) = y := fun y hy =>
    ⟨_, map_mem_boundaryCurveClasses (Homeomorph.refl _) hid' hid (fun _ h => h)
      (map_mem_boundaryCurveClasses Φ.symm.toHomeomorph hinv hj hbΦ' hy), (congrArg μ
        (map_leftInverse hid' hid (fun _ => rfl) (v ^ 2) _)).trans
          (map_leftInverse hinv hj Φ.apply_symm_apply (v ^ 2) y)⟩
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hB' y hy
    obtain ⟨L, hL, n, rfl⟩ := exists_isBoundaryCurve T₂ hM ψ hval hx
    obtain ⟨i, L', m, hi, hL', e⟩ := T₂.exists_isEdgeLink_of_isBoundaryCurve hM hL R v
    refine ⟨v ^ n * v ^ m, χ (MullerAlgebra.mk R v L'),
      ⟨eE i, (hbd i).1 hi, (hedge i L' hL' _).2 rfl⟩, ?_⟩
    rw [e]
    simp only [map_smul, smul_smul, Units.val_mul]
    rfl
  · rintro y ⟨a, ha, hy⟩
    obtain ⟨i, rfl⟩ := eE.surjective a
    obtain ⟨L, hL, hLb⟩ := T₂.exists_isEdgeLink_isBoundaryCurve hM
      ((T₂.gluing_isBoundaryEdge_iff i).1 ((hbd i).2 ha))
    obtain rfl := (hedge i L hL y).1 hy
    obtain ⟨μt, hμt, hbal, hvalt⟩ := hM.hasBalancedTraces_any v T₂
    obtain ⟨τ, hτ, hτv, -⟩ := T₂.exists_torusEmbedding hM μt hμt hbal hvalt
    refine ⟨?_, fun b => ?_, fun b c h => ?_⟩
    · obtain ⟨x, hx, n, e⟩ := exists_mem_boundaryCurveClasses T₂ hM ψ hval hLb
      refine ⟨v ^ n, _, hB x hx, ?_⟩
      show μ (map hid R (v ^ 2) (ψ (MullerAlgebra.mk R v L))) = _
      rw [e, map_smul, map_smul]
    · obtain ⟨b, rfl⟩ := hχ.2 b
      obtain ⟨b', hb'⟩ := T₂.exists_mk_mul_eq_mul_mk hM hτ hτv ((hbd i).2 ha) hL b
      exact ⟨χ b', by rw [← map_mul, hb', map_mul]⟩
    · obtain ⟨b, rfl⟩ := hχ.2 b
      obtain ⟨c, rfl⟩ := hχ.2 c
      rw [← map_mul, ← map_mul] at h
      have h1 := congrArg τ (hχ.1 h)
      rw [map_mul, map_mul, hτv i L hL] at h1
      exact congrArg χ (hτ ((Canon.BasedQuantumTorus.isUnit_monomial v _ _).mul_right_cancel h1))

include hΔ in
/-- The classes of the boundary arcs are normal in the skein algebra and can be cancelled. -/
theorem boundaryCurveClasses_normal
    {x : MullerSkein MS.orientation (U : Set S)ᶜ R (v ^ 2)}
    (hx : x ∈ boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2)) :
    (∀ a, ∃ a', x * a = a' * x) ∧ ∀ a b, a * x = b * x → a = b := by
  obtain ⟨h1, h2⟩ := exists_smul_boundaryEdge MS hΔ (R := R) v
  obtain ⟨u, y, hy, rfl⟩ := h1 x hx
  refine ⟨fun a => ?_, fun a b h => (h2 y hy).2.2 a b ?_⟩
  · obtain ⟨a', ha'⟩ := (h2 y hy).2.1 a
    exact ⟨a', by rw [smul_mul_assoc, ha', mul_smul_comm]⟩
  · have := congrArg (((u⁻¹ : Rˣ) : R) • ·) h
    simpa [smul_smul] using this

include hΔ in
/-- **The localized skein algebra is the Ore localisation at the boundary arcs.** Let a marked
surface have a triangulation, and let its skein algebra have a skew field of fractions. A subalgebra
of the skew field is the localized skein algebra exactly when it is the Ore localisation of the
skein algebra at the products of the boundary arcs: the classes of the simple arcs that are
homotopic to an arc in the boundary. -/
theorem isLocalizedAlgebra_iff_exists_oreLocalization {K : Type*} [DivisionRing K] [Algebra R K]
    {φ : MullerSkein MS.orientation (U : Set S)ᶜ R (v ^ 2) →ₐ[R] K}
    (hφ : IsSkewFieldOfFractions φ.toRingHom) (L : Subalgebra R K) :
    IsLocalizedAlgebra MS.orientation v Δ φ L ↔
      ∃ (_ : OreSet (Submonoid.closure
          (boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2))))
        (Θ : OreLocalization (Submonoid.closure
            (boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2)))
          (MullerSkein MS.orientation (U : Set S)ᶜ R (v ^ 2)) ≃ₐ[R] L),
        ∀ a, (Θ (a /ₒ 1) : K) = φ a := by
  obtain ⟨h1, h2⟩ := exists_smul_boundaryEdge MS hΔ (R := R) v
  have : Nontrivial (MullerSkein MS.orientation (U : Set S)ᶜ R (v ^ 2)) :=
    φ.toRingHom.domain_nontrivial
  have hle := IsLocalizedAlgebra.adjoinInv_le_of_smul φ h1
  have hge := IsLocalizedAlgebra.adjoinInv_le_of_smul φ fun y hy => (h2 y hy).1
  rw [exists_algEquiv_iff_eq_adjoin hφ.1
    (fun h0 => zero_ne_one ((boundaryCurveClasses_normal MS hΔ v h0).2 0 1 (by simp)))
    fun x hx => (boundaryCurveClasses_normal MS hΔ v hx).1]
  exact ⟨fun h => h.2.2.trans (hge.antisymm hle), fun h => ⟨hΔ, hφ, h.trans (hle.antisymm hge)⟩⟩

include hΔ in
/-- **The localized skein algebra by generators and relations is the Ore localisation at the
boundary arcs**, on a triangulated marked surface. -/
theorem exists_oreLocalization_algEquiv_localizedSkeinAlgebra :
    ∃ (_ : OreSet (Submonoid.closure
        (boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2))))
      (Θ : OreLocalization (Submonoid.closure
          (boundaryCurveClasses MS.orientation (U : Set S)ᶜ R (v ^ 2)))
        (MullerSkein MS.orientation (U : Set S)ᶜ R (v ^ 2)) ≃ₐ[R]
          localizedSkeinAlgebra MS.orientation (U : Set S)ᶜ R (v ^ 2)),
      ∀ a, Θ (a /ₒ 1) = toLocalizedSkeinAlgebra MS.orientation (U : Set S)ᶜ R (v ^ 2) a := by
  obtain ⟨i⟩ := nonempty_oreSet_closure
    (fun x hx => (boundaryCurveClasses_normal MS hΔ (R := R) v hx).1)
    fun x hx => (boundaryCurveClasses_normal MS hΔ v hx).2
  exact ⟨i, exists_algEquiv_localizationHom _⟩

end Skein.MullerSkein
