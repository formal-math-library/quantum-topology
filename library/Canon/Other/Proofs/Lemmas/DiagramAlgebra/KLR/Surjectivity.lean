import Canon.Other.Proofs.DiagramAlgebra.KLR.Form
import Canon.Other.Proofs.Lemmas.Category.GradedProjective
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.InducedLocal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.DividedPowerLocal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SmallWeights
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Tail

/-!
# Indecomposable projective modules of KLR algebras

Over a field every indecomposable graded projective `R(ν)`-module has scalars as endomorphisms
modulo nilpotents, and its class is obtained from the unit by multiplying with classes of divided
powers and adding. The proof is by induction on the number of strands and downwards on the length
`n` of an equally coloured tail through which the module passes: modulo the tails of length
`n + 1`, a module induced from `Q ⊠ θ_i^(n)` has the endomorphisms of `Q ⊠ θ_i^(n)`.

## Main statements

* `Canon.KLR.isAbsolutelyLocal_of_isLocalRing`: indecomposables are absolutely local.
* `Canon.KLR.eq_top_of_divided_powers`: the classes of products of divided powers span `K₀(R)`.
-/

noncomputable section

namespace Canon

open CategoryTheory Limits GradedProjective TensorProduct

open scoped Classical

/-- Regrouping of a retraction through the image of a composite. -/
lemma map_comp_regroup {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {W W' : D} {X X' X'' : C}
    (a : W ⟶ F.obj X) (f : X ⟶ X') (g : X' ⟶ X'') (b : F.obj X'' ⟶ W') (w : W' ⟶ W') :
    (a ≫ F.map f) ≫ (F.map g ≫ b) ≫ w = (a ≫ F.map (f ≫ g) ≫ b) ≫ w := by
  simp

namespace GradedProjective

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] {X Y : GradedProjective 𝒜}

/-- The shift, as a linear map on maps. -/
def shiftMapHom (c : ℤ) : (X ⟶ Y) →ₗ[k] ((shift c).obj X ⟶ (shift c).obj Y) where
  toFun f := (shift c).map f
  map_add' _ _ := hom_ext rfl
  map_smul' _ _ := hom_ext rfl

end GradedProjective

namespace KLR

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)

lemma K0.of_shift {ν : I →₀ ℕ} (c : ℤ) (Y : Proj P ν) :
    K0.of P ((shift c).obj Y) = (LaurentPolynomial.T c : LaurentPolynomial ℤ) • K0.of P Y := by
  rw [K0.of, K0.of, ← map_smul, GradedProjective.K0.T_smul_of]

lemma K0.of_iso {ν : I →₀ ℕ} {Y Z : Proj P ν} (e : Y ≅ Z) : K0.of P Y = K0.of P Z := by
  rw [K0.of, K0.of, GradedProjective.K0.of_eq_of_iso e]

/-- The corner of the tails of `n` letters is made of juxtapositions up to longer tails. -/
lemma splitsModulo_juxtapose {k : Type v} [CommRing k] (P : KLRParameters D k) (μ : I →₀ ℕ) (i : I)
    (n : ℕ) :
    SplitsModulo (juxtapose P μ (Finsupp.single i n))
      (tensorDegreePiece P μ (Finsupp.single i n))
      (degreePiece P (μ + Finsupp.single i n)) (tailUnit P _ i (n + 1)) where
  mem y := by
    rw [Algebra.TensorProduct.one_def, juxtapose_one, concatUnit_single]
    exact tailUnit_mul_mem P y
  indep := (isInternal_degreePiece P _).submodule_iSupIndep
  iSup_eq_top := iSup_degreePiece P
  iSup_eq_top' := iSup_tensorPiece (iSup_degreePiece P) (iSup_degreePiece P)
  mem_zero := tailUnit_mem_degreePiece P i (n + 1)

variable {P}

/-- A module with local endomorphism ring that passes through a tail of `n` letters but none of
`n + 1` is absolutely local, and its class is that of an induced module up to classes of modules
that pass through longer tails. -/
lemma isAbsolutelyLocal_of_retract_induced {μ : I →₀ ℕ} {i : I} {n : ℕ}
    (S : Submodule (LaurentPolynomial ℤ) (K0 P)) {Q : Proj P μ} (hQ : IsAbsolutelyLocal Q)
    (hX : K0.of P (indObj P Q (dividedPowerSummand P i n)) ∈ S)
    (hrest : ∀ Y : Proj P (μ + Finsupp.single i n), IsLocalRing (End Y) →
      (∀ p q, Y.idem p q ∈ factorIdeal k (tailUnit P _ i (n + 1))) → K0.of P Y ∈ S)
    {Y : Proj P (μ + Finsupp.single i n)} [IsLocalRing (End Y)]
    (hY : ¬∀ p q, Y.idem p q ∈ factorIdeal k (tailUnit P _ i (n + 1))) {c : ℤ}
    (s : Y ⟶ (shift c).obj (indObj P Q (dividedPowerSummand P i n)))
    (r : (shift c).obj (indObj P Q (dividedPowerSummand P i n)) ⟶ Y) (h : s ≫ r = 𝟙 Y) :
    IsAbsolutelyLocal Y ∧ K0.of P Y ∈ S := by
  refine isAbsolutelyLocal_of_retract_map
    (map_mem_of_mem_tensorPiece (juxtapose P μ (Finsupp.single i n))
      (juxtapose_mem_degreePiece P μ (Finsupp.single i n)))
    (splitsModulo_juxtapose P μ i n) (degreePiece_fg P)
    (S.comap (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
      (fun ν => GradedProjective.K0 (degreePiece P ν)) (μ + Finsupp.single i n)))
    (L := boxObj Q (dividedPowerSummand P i n))
    (isAbsolutelyLocal_boxObj (degreePiece_fg P (ν := μ)) (degreePiece_bddBelow P)
      (degreePiece_bddBelow P) hQ (isAbsolutelyLocal_dividedPowerSummand P i n))
    hX hrest hY s r h

variable (P)

lemma exists_retract_indObj {μ : I →₀ ℕ} {i : I} {n : ℕ} {Y : Proj P (μ + Finsupp.single i n)}
    [IsLocalRing (End Y)]
    (hY : ∀ p q, Y.idem p q ∈ factorIdeal k (tailUnit P (μ + Finsupp.single i n) i n)) :
    ∃ (Q : Proj P μ) (c : ℤ) (_ : IsLocalRing (End Q))
      (s : Y ⟶ (shift c).obj (indObj P Q (dividedPowerSummand P i n)))
      (r : (shift c).obj (indObj P Q (dividedPowerSummand P i n)) ⟶ Y), s ≫ r = 𝟙 Y := by
  obtain ⟨c, s, r, hsr⟩ := GradedProjective.exists_retract
    (isInternal_degreePiece P _).submodule_iSupIndep (iSup_degreePiece P)
    (tailUnit_mem_degreePiece P i n) (tailUnit_mul_self P i n) hY
  let X₀ := indObj P (free (𝒜 := degreePiece P μ) 0)
    (free (𝒜 := degreePiece P (Finsupp.single i n)) 0)
  let ε : GradedProjective.ofIdempotent 0 (tailUnit P (μ + Finsupp.single i n) i n)
      (tailUnit_mem_degreePiece P i n) (tailUnit_mul_self P i n) ≅ X₀ :=
    isoOfEquiv (Y := X₀) (Equiv.prodUnique Unit Unit).symm
      (fun _ => show (0 : ℤ) + 0 = 0 from add_zero 0)
      (Matrix.ext fun _ _ => show juxtapose P _ _ (1 ⊗ₜ 1) = tailUnit P _ i n by
        rw [juxtapose_one, concatUnit_single])
  let s' := s ≫ (shift c).map ε.hom
  let r' := (shift c).map ε.inv ≫ r
  have hsr' : s' ≫ r' = 𝟙 Y := by
    simp only [s', r', Category.assoc]
    rw [← Functor.map_comp_assoc, ε.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      hsr]
  obtain ⟨N, Q, σ, ρ, -, -, hsum, hloc, -⟩ := GradedProjective.exists_local_decomposition
    (degreePiece_fg P (ν := μ)) (free (𝒜 := degreePiece P μ) 0)
  let Φ : (X₀ ⟶ X₀) →ₗ[k] (Y ⟶ Y) := Linear.leftComp k Y s' ∘ₗ
    Linear.rightComp k ((shift c).obj X₀) r' ∘ₗ shiftMapHom c
  let L (t : Fin N) : End (free (𝒜 := degreePiece P (Finsupp.single i n)) 0) →ₗ[k] (Y ⟶ Y) :=
    Φ ∘ₗ pairMapRight _ (juxtapose_mem_degreePiece P _ _) (ρ t ≫ σ t)
  set G : Set (End (free (𝒜 := degreePiece P (Finsupp.single i n)) 0)) :=
    {g | ∃ d, ∃ (u : free 0 ⟶ (shift d).obj (dividedPowerSummand P i n))
      (v : (shift d).obj (dividedPowerSummand P i n) ⟶ free 0), u ≫ v = g}
  have hG : (1 : End (free (𝒜 := degreePiece P (Finsupp.single i n)) 0)) ∈ Submodule.span k G :=
    mem_span_factor (isInternal_degreePiece P _).submodule_iSupIndep (iSup_degreePiece P)
      (dividedPowerIdempotent_mem_degreePiece P i n) (dividedPowerIdempotent_mul_self P i n) (𝟙 _)
      fun _ _ => one_mem_factorIdeal_dividedPower P i n
  have hY1 : (1 : End Y) ∈ Submodule.span k {h | ∃ t, ∃ g ∈ G, L t g = h} := by
    have e : 𝟙 Y = ∑ t, L t 1 := by
      have e0 := map_sum (Φ ∘ₗ pairMapLeft _ (juxtapose_mem_degreePiece P μ (Finsupp.single i n))
        (𝟙 (free (𝒜 := degreePiece P (Finsupp.single i n)) 0))) (fun t => ρ t ≫ σ t) Finset.univ
      rw [hsum] at e0
      refine Eq.trans ?_ e0
      show 𝟙 Y = s' ≫ (shift c).map (𝟙 X₀) ≫ r'
      rw [CategoryTheory.Functor.map_id, Category.id_comp, hsr']
    show 𝟙 Y ∈ Submodule.span k {h : Y ⟶ Y | ∃ t, ∃ g ∈ G, L t g = h}
    rw [e]
    refine sum_mem fun t _ => ?_
    have := Submodule.mem_map_of_mem (f := L t) hG
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨t, g, hg, rfl⟩
  obtain ⟨_, ⟨t, g, ⟨d, u, v, rfl⟩, rfl⟩, hu⟩ := exists_isUnit_of_mem_span hY1
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  let ε' : (shift c).obj (indObj P (Q t) ((shift d).obj (dividedPowerSummand P i n))) ≅
      (shift (d + c)).obj (indObj P (Q t) (dividedPowerSummand P i n)) :=
    (shift c).mapIso (pairShiftRightIso _ _ d (Q t) _).symm ≪≫ shiftShiftIso _ d c _ rfl
  refine ⟨Q t, d + c, hloc t,
    (s' ≫ (shift c).map (pairMap _ (juxtapose_mem_degreePiece P _ _) (ρ t) u)) ≫ ε'.hom,
    ε'.inv ≫ ((shift c).map (pairMap _ (juxtapose_mem_degreePiece P _ _) (σ t) v) ≫ r') ≫ w, ?_⟩
  refine Eq.trans ?_ hw
  show (_ ≫ ε'.hom) ≫ ε'.inv ≫ _ = (s' ≫ (shift c).map (pairMap _ _ (ρ t ≫ σ t) (u ≫ v)) ≫ r') ≫ w
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ε'.hom_inv_id_assoc _)).trans ?_)
  rw [pairMap_comp]
  exact map_comp_regroup (shift c) _ _ _ _ _

lemma exists_hasTail_one {ν : I →₀ ℕ} (h : 0 < size ν) (s : Seq ν) : ∃ i, HasTail s.1 i 1 := by
  have hl : s.1.length - 1 < s.1.length := by rw [Seq.length_eq]; omega
  refine ⟨s.1[s.1.length - 1], by omega, fun q h1 h2 => ?_⟩
  obtain rfl : q = s.1.length - 1 := by omega
  exact List.getElem?_eq_getElem hl

lemma exists_tail_one {ν : I →₀ ℕ} (h : 0 < size ν) (Y : Proj P ν) [IsLocalRing (End Y)] :
    ∃ i, ∀ p q, Y.idem p q ∈ factorIdeal k (tailUnit P ν i 1) := by
  obtain ⟨s, hs⟩ :=
    exists_idem_mem_factorIdeal (Y := Y) (e P) (e_mem_degreePiece P) (sum_e P)
  obtain ⟨i, hi⟩ := exists_hasTail_one h s
  exact ⟨i, fun p q => factorIdeal_le_of_mem (by
    simpa [e_mul_tailUnit, hi] using
      mul_mem_factorIdeal (k := k) (tailUnit P ν i 1) (e P s) 1) (hs p q)⟩

lemma eq_zero_of_size_eq_zero {ν : I →₀ ℕ} (h : size ν = 0) : ν = 0 := by
  rw [size, Multiset.card_eq_zero] at h
  ext a
  simpa using congrArg (Multiset.count a) h

lemma isAbsolutelyLocal_unitModule : IsAbsolutelyLocal (unitModule P) := by
  refine ⟨fun h => ?_, fun f => ?_⟩
  · have h1 : algebraMap k (KLRAlgebra P (0 : I →₀ ℕ)) 1 = algebraMap k _ 0 := by
      rw [map_one, map_zero]
      exact congrFun (congrFun (congrArg matrix h) ()) ()
    exact one_ne_zero ((algebraMap_bijective_of_weight_zero P rfl).1 h1)
  · obtain ⟨c, hc⟩ := (algebraMap_bijective_of_weight_zero P rfl).2
      (matrix (X := unitModule P) (Y := unitModule P) f () ())
    refine ⟨c, 1, ?_⟩
    rw [pow_one, sub_eq_zero, Algebra.algebraMap_eq_smul_one]
    refine GradedProjective.hom_ext (Matrix.ext fun _ _ => ?_)
    exact hc.symm.trans (Algebra.algebraMap_eq_smul_one c)

/-- Indecomposable modules are absolutely local, and their classes lie in every submodule that
holds the unit and is closed under multiplication by divided powers. -/
theorem isAbsolutelyLocal_and_mem (S : Submodule (LaurentPolynomial ℤ) (K0 P))
    (h1 : K0.of P (unitModule P) ∈ S)
    (hmul : ∀ x ∈ S, ∀ i n, indProduct P x (K0.of P (dividedPowerSummand P i n)) ∈ S)
    {ν : I →₀ ℕ} (Y : Proj P ν) (hY : IsLocalRing (End Y)) :
    IsAbsolutelyLocal Y ∧ K0.of P Y ∈ S := by
  induction hs : size ν using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl := eq_zero_of_size_eq_zero hs
    obtain ⟨c, s, r, hsr⟩ := GradedProjective.exists_retract (X := Y)
      (isInternal_degreePiece P _).submodule_iSupIndep (iSup_degreePiece P)
      (SetLike.GradedOne.one_mem (A := degreePiece P 0)) (mul_one 1)
      (fun p q => by simpa using mul_mem_factorIdeal (k := k) 1 (Y.idem p q) 1)
    have h0 : 𝟙 Y ≠ 0 := fun e => one_ne_zero (α := End Y) e
    have hL := (isAbsolutelyLocal_unitModule P).shift c
    refine ⟨IsAbsolutelyLocal.of_retract hL h0 s r hsr, ?_⟩
    have : IsLocalRing (End ((shift c).obj (GradedProjective.ofIdempotent 0 1
        (SetLike.GradedOne.one_mem (A := degreePiece P 0)) (mul_one 1)))) := hL.isLocalRing
    obtain ⟨ι⟩ := nonempty_iso_of_retract s r hsr h0
    rw [K0.of_iso P ι, K0.of_shift]
    exact S.smul_mem _ h1
  obtain ⟨i, hi⟩ := exists_tail_one P (hs ▸ hN) Y
  suffices key : ∀ (j : ℕ) {ν : I →₀ ℕ} (n : ℕ), size ν = N → 1 ≤ n → ν i - n = j →
      ∀ (Y : Proj P ν), IsLocalRing (End Y) →
        (∀ p q, Y.idem p q ∈ factorIdeal k (tailUnit P ν i n)) →
          IsAbsolutelyLocal Y ∧ K0.of P Y ∈ S from key _ 1 hs le_rfl rfl Y hY hi
  clear hs hY hi Y ν
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro ν n hs hn hj Y hY hYn
  have hne : ∀ m, (∀ p q, Y.idem p q ∈ factorIdeal k (tailUnit P ν i m)) → m ≤ ν i :=
    fun m hm => by
      by_contra hlt
      refine one_ne_zero (α := End Y) (hom_ext (Matrix.ext fun p q => ?_))
      have h := hm p q
      rw [tailUnit_eq_zero P (by omega)] at h
      exact eq_zero_of_mem_factorIdeal_zero h
  by_cases hnext : ∀ p q, Y.idem p q ∈ factorIdeal k (tailUnit P ν i (n + 1))
  · have := hne _ hnext
    exact ihj _ (by omega) (n + 1) hs (by omega) rfl Y hY hnext
  obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i n :=
    ⟨ν - Finsupp.single i n, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (hne n hYn))).symm⟩
  obtain ⟨Q, c, hQ, s, r, hsr⟩ := exists_retract_indObj P hYn
  have hQ' := ih (size μ) (by rw [size_add, size_single] at hs; omega) Q hQ rfl
  refine isAbsolutelyLocal_of_retract_induced S hQ'.1 ?_ (fun Z hZ hZn => ?_) hnext s r hsr
  · rw [← indProduct_of]
    exact hmul _ hQ'.2 i n
  · have := hne n hYn
    by_cases hlt : n + 1 ≤ (μ + Finsupp.single i n) i
    · exact (ihj _ (by omega) (n + 1) hs (by omega) rfl Z hZ hZn).2
    · exfalso
      refine one_ne_zero (α := End Z) (hom_ext (Matrix.ext fun p q => ?_))
      have h := hZn p q
      rw [tailUnit_eq_zero P (by omega)] at h
      exact eq_zero_of_mem_factorIdeal_zero h

/-- Over a field every indecomposable graded projective module is absolutely local. -/
theorem isAbsolutelyLocal_of_isLocalRing {ν : I →₀ ℕ} (Y : Proj P ν)
    (hY : IsLocalRing (End Y)) : IsAbsolutelyLocal Y :=
  (isAbsolutelyLocal_and_mem P ⊤ Submodule.mem_top (fun _ _ _ _ => Submodule.mem_top) Y hY).1

/-- The Grothendieck group is spanned by the products of divided powers. -/
theorem eq_top_of_divided_powers (S : Submodule (LaurentPolynomial ℤ) (K0 P))
    (h1 : K0.of P (unitModule P) ∈ S)
    (hmul : ∀ x ∈ S, ∀ i n, indProduct P x (K0.of P (dividedPowerSummand P i n)) ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | add a b ha hb => exact S.add_mem (ha trivial) (hb trivial)
  | of ν x =>
    have h := span_local_eq_top (degreePiece_fg P (ν := ν))
      (S.comap (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
        (fun μ => GradedProjective.K0 (degreePiece P μ)) ν))
      fun Z hZ => (isAbsolutelyLocal_and_mem P S h1 hmul Z hZ).2
    exact (Submodule.mem_comap.1 (h.ge (Submodule.mem_top (x := x))) :)

end KLR

end Canon

end
