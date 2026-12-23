import Canon.Lemmas.MainEquivalence.Lines.DegreeDifference

/-!
# Pairs of bundles whose degrees do not differ by a given number

For two families of bundles on a curve over one prestack, the points where the degrees of the lines
of a representation of dimension one differ by a given number are open and closed.  So they are the
open part for the equations of the other points, too.

## Main results

* `MainEquivalence.cutOut_avoiding_of_isField`: sets of points that are given over fields by
  finitely many functions, as open sets.
* `MainEquivalence.cutOut_avoiding_degree_eq_add`: the points where the degrees do not differ by a
  given number.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace MainEquivalence

/-- **A set of points that is given over fields** by finitely many functions, of which not all
vanish there, is the open part for these functions. -/
theorem cutOut_avoiding_of_isField {k : Type u} [CommRing k] {W : ClassicalPrestack k}
    {S : Set W.obj} (hS : ∀ b, b ∈ S ↔ ∀ ⦃c⦄ (_ : b ⟶ c), IsField (W.p.obj c) → c ∈ S)
    (h : ∀ a : W.obj, ∃ t : Finset (W.p.obj a), ∀ (b : W.obj) (φ : a ⟶ b),
      IsField (W.p.obj b) → (b ∈ S ↔ ∃ x ∈ t, (W.p.map φ).hom x ≠ 0)) :
    CutOut W (avoiding W S) S := by
  intro a _
  obtain ⟨t, ht⟩ := h a
  -- a point over a field under a given one, where the elements of a prime ideal vanish
  have key {b : W.obj} (p : Ideal (W.p.obj b)) [p.IsPrime] : ∃ (c : W.obj) (χ : b ⟶ c),
      IsField (W.p.obj c) ∧ ∀ x, (W.p.map χ).hom x = 0 ↔ x ∈ p := by
    have key {T : CommAlgCat.{u} k} (f : W.p.obj b ⟶ T) (hT : IsField T) :
        ∃ (c : W.obj) (χ : b ⟶ c), IsField (W.p.obj c) ∧
          ∀ x, (W.p.map χ).hom x = 0 ↔ f.hom x = 0 := by
      obtain ⟨c, χ, hχ⟩ := W.exists_lift b f
      obtain rfl : W.p.obj c = T := IsHomLift.codomain_eq W.p f χ
      obtain rfl := IsHomLift.eq_of_isHomLift W.p f χ
      exact ⟨c, χ, hT, fun _ => Iff.rfl⟩
    obtain ⟨c, χ, hc, hχ⟩ := key
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (W.p.obj b) p.ResidueField))
      (Field.toIsField p.ResidueField)
    exact ⟨c, χ, hc, fun x => (hχ x).trans Ideal.algebraMap_residueField_eq_zero⟩
  refine ⟨t, fun b φ hb => ⟨⟨fun h x hx => ?_, fun h c χ hc hcS => ?_⟩, fun h => ?_, fun h => ?_⟩⟩
  · by_contra h₀
    obtain ⟨p, hp, hx'⟩ : ∃ p : Ideal (W.p.obj b), p.IsPrime ∧ (W.p.map φ).hom x ∉ p := by
      by_contra! h₁
      exact h₀ (IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 h₁))
    obtain ⟨c, χ, hc, hχ⟩ := key p
    have := hc.nontrivial
    exact h c χ this ((ht c (φ ≫ χ) hc).2 ⟨x, hx, by
      rw [W.p.map_comp]
      exact mt (hχ _).1 hx'⟩)
  · obtain ⟨p⟩ : Nonempty (PrimeSpectrum (W.p.obj c)) := inferInstance
    obtain ⟨z, ψ, hz, -⟩ := key p.1
    obtain ⟨x, hx, h₁⟩ := (ht z (φ ≫ χ ≫ ψ) hz).1 ((hS c).1 hcS ψ hz)
    rw [W.p.map_comp] at h₁
    exact h₁ ((congrArg (W.p.map (χ ≫ ψ)).hom (h x hx)).trans (map_zero _))
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨z, ψ, hz, hψ⟩ := key m
    obtain ⟨x, hx, h₁⟩ := (ht z (φ ≫ ψ) hz).1 ((hS b).1 h ψ hz)
    rw [W.p.map_comp] at h₁
    exact h₁ ((hψ _).2 (hle (Ideal.subset_span ⟨x, hx, rfl⟩)))
  · refine (hS b).2 fun c χ hc => (ht c (φ ≫ χ) hc).2 ?_
    by_contra! h₀
    have hle : Ideal.span ((W.p.map φ).hom '' (t : Set (W.p.obj a))) ≤
        RingHom.ker (W.p.map χ).hom := Ideal.span_le.2 fun y ⟨x, hx, e⟩ => by
      have := h₀ x hx
      rw [W.p.map_comp] at this
      exact e ▸ this
    rw [h, top_le_iff, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one] at hle
    have := hc.nontrivial
    exact one_ne_zero hle

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1) {Z : ClassicalPrestack k}
  (F F' : Z.toBasedCategory ⥤ᵇ (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).toBasedCategory)

include hW

/-- **The points where the degrees do not differ by a given number** are cut out, too. -/
theorem cutOut_avoiding_degree_eq_add {w : ℤ} {S : Set Z.obj}
    (hS : ∀ z, z ∈ S ↔ ∀ ⦃z'⦄ (_ : z ⟶ z'), IsField (Z.p.obj z') →
      ∀ d, HasFibreDegree ((BunPoint.torsor (F.obj z')).associatedBundle W) d →
        HasFibreDegree ((BunPoint.torsor (F'.obj z')).associatedBundle W) (d + w)) :
    CutOut Z (avoiding Z S) S := by
  refine cutOut_avoiding_of_isField (fun b =>
    ⟨fun h c χ _ => (hS c).2 fun _ g => (hS b).1 h (χ ≫ g),
      fun h => (hS b).2 fun c χ hc => (hS c).1 (h χ hc) (𝟙 c) hc⟩) fun a => ?_
  obtain ⟨n, e, d, he, hd⟩ := exists_degree_idempotents_obj hW F a
  obtain ⟨n', e', d', he', hd'⟩ := exists_degree_idempotents_obj hW F' a
  classical
  refine ⟨(Finset.univ.filter fun p : Fin n × Fin n' => d' p.2 = d p.1 + w).image
    fun p => e p.1 * e' p.2, fun b φ hb => ?_⟩
  have := hb.isDomain
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := he.exists_map_eq_one (Z.p.map φ).hom.toRingHom
    obtain ⟨i', hi'⟩ := he'.exists_map_eq_one (Z.p.map φ).hom.toRingHom
    refine ⟨_, ⟨i, i', ?_, rfl⟩, ?_⟩
    · exact ((hd' φ inferInstance i' hi' _).1
        ((hS b).1 h (𝟙 b) hb _ ((hd φ inferInstance i hi _).2 rfl))).symm
    · rw [map_mul]
      exact ((congrArg₂ (· * ·) hi hi').trans (one_mul 1)).trans_ne one_ne_zero
  · rintro ⟨_, ⟨i, i', hi, rfl⟩, h₀⟩
    rw [map_mul, mul_ne_zero_iff] at h₀
    have h₁ := (IsIdempotentElem.iff_eq_zero_or_one.1
      ((he.idem i).map (Z.p.map φ).hom)).resolve_left h₀.1
    have h₂ := (IsIdempotentElem.iff_eq_zero_or_one.1
      ((he'.idem i').map (Z.p.map φ).hom)).resolve_left h₀.2
    refine (hS b).2 fun c χ hc q hq => ?_
    have := hc.isDomain
    have h₃ {x : Z.p.obj a} (hx : (Z.p.map φ).hom x = 1) : (Z.p.map (φ ≫ χ)).hom x = 1 := by
      rw [Z.p.map_comp]
      exact (congrArg (Z.p.map χ).hom hx).trans (map_one _)
    rw [hd' (φ ≫ χ) inferInstance i' (h₃ h₂), (hd (φ ≫ χ) inferInstance i (h₃ h₁) q).1 hq, hi]

end MainEquivalence

end
