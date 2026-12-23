import Canon.Other.Proofs.Category.GradedProjective.Biproduct
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Strata
import Canon.Other.Proofs.Lemmas.Category.Split.GrothendieckLayers
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.RingTheory.OrzechProperty

/-!
# Grothendieck groups of stratified algebras

The classes of the members of a stratified family whose layer is faithful span the Grothendieck
group, provided that every other layer vanishes and that finitely generated projective modules
over the scalars are stably free. Over a field they are a basis.

## Main statements

* `Canon.GradedProjective.isSumThrough_of_mem_entryIdeal`: maps with entries in the ideal of a set
  are sums of maps through shifts of its members.
* `Canon.GradedProjective.IsStratified.span_eq_top`: the faithful layers span.
* `Canon.GradedProjective.IsStratified.linearIndependent`: over a field they are independent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Canon

/-- Generators indexed by the type of an independent family are independent. -/
lemma linearIndependent_of_span_eq_top {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] {v w : ι → V} (hv : Submodule.span R (Set.range v) = ⊤)
    (hw : LinearIndependent R w) : LinearIndependent R v := by
  classical
  have : Module.Finite R V := ⟨hv ▸ Submodule.fg_span (Set.finite_range v)⟩
  rw [Fintype.linearIndependent_iff'] at hw ⊢
  refine LinearMap.ker_eq_bot.2 (OrzechProperty.injective_of_surjective_of_injective _ _
    (LinearMap.ker_eq_bot.1 hw) fun x => ?_)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hv ▸ Submodule.mem_top (x := x))
  exact ⟨c, by simp [← hc]⟩

namespace GradedProjective

open scoped Classical

universe w u

section commRing

variable {k : Type w} {A : Type u} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

/-- The zero module. -/
def zeroObj (𝒜 : ℤ → Submodule k A) : GradedProjective 𝒜 where
  index := PEmpty
  deg := PEmpty.elim
  idem := 0
  idem_mem _ _ := zero_mem _
  idem_mul_idem := Matrix.mul_zero _

instance : HasZeroObject (GradedProjective 𝒜) :=
  ⟨⟨zeroObj 𝒜, (IsZero.iff_id_eq_zero _).2 (hom_ext (Matrix.ext fun i => i.elim))⟩⟩

instance : HasFiniteBiproducts (GradedProjective 𝒜) :=
  have : HasFiniteProducts (GradedProjective 𝒜) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

variable {S : Set (GradedProjective 𝒜)} {W X Y Z : GradedProjective 𝒜}

lemma comp_mem_entryIdeal (u : W ⟶ X) {g : X ⟶ Y} (v : Y ⟶ Z)
    (hg : ∀ i j, matrix g i j ∈ entryIdeal S) (i : W.index) (j : Z.index) :
    matrix (u ≫ g ≫ v) i j ∈ entryIdeal S := by
  rw [matrix_comp, matrix_comp, ← Matrix.mul_assoc]
  exact mul_matrix_mul_mem_entryIdeal hg _ _ i j

/-- A sum of maps through shifts of the members has entries in their ideal. -/
lemma mem_entryIdeal_of_isSumThrough {f : X ⟶ Y} (h : IsSumThrough (shiftsOf S) f) (i : X.index)
    (j : Y.index) : matrix f i j ∈ entryIdeal S := by
  obtain ⟨ι, _, Z, u, v, hZ, rfl⟩ := h
  show matrixHom X Y (∑ t, u t ≫ v t) i j ∈ _
  rw [map_sum, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  obtain ⟨L, hL, c, e⟩ := hZ t
  show matrix (u t ≫ v t) i j ∈ _
  rw [← Category.id_comp (v t)]
  refine comp_mem_entryIdeal (u t) (v t) ?_ i j
  rw [e]
  exact fun i j => idem_mem_entryIdeal (X := L) hL i j

variable (hind : iSupIndep 𝒜) (htop : ⨆ n, 𝒜 n = ⊤)

include hind htop in
/-- A map with entries in the ideal of a set of modules is a sum of maps through shifts of its
members. -/
theorem isSumThrough_of_mem_entryIdeal (f : X ⟶ Y) (hf : ∀ i j, matrix f i j ∈ entryIdeal S) :
    IsSumThrough (shiftsOf S) f := by
  have h := mem_span_through hind htop f hf
  clear hf
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨Z, hZ, u, v, rfl⟩ := hg
    exact IsSumThrough.of_factor (.of_mem hZ) u v
  | zero => exact IsSumThrough.zero
  | add _ _ _ _ hg hg' => exact hg.add hg'
  | smul c g _ hg => simpa using hg.comp_left (c • 𝟙 X)

/-- A map between two shifts of a module is an endomorphism of the degree of their difference. -/
lemma matrix_mem_endPiece_shift {L : GradedProjective 𝒜} {d d' : ℤ}
    (f : (shift d).obj L ⟶ (shift d').obj L) :
    matrix (X := (shift d).obj L) (Y := (shift d').obj L) f ∈ endPiece L (d - d') :=
  ⟨fun i j => by
    rw [show L.deg i - L.deg j + (d - d') = L.deg i + d - (L.deg j + d') by ring]
    exact matrix_mem (X := (shift d).obj L) (Y := (shift d').obj L) f i j,
    idem_mul_matrix (X := (shift d).obj L) f, matrix_mul_idem (Y := (shift d').obj L) f⟩

variable {N : ℕ} {M : Fin N → GradedProjective 𝒜}

namespace IsStratified

/-- Every module is a summand of a sum of shifts of the members. -/
lemma isSummandOfSum (hM : IsStratified M) (hind : iSupIndep 𝒜) (htop : ⨆ n, 𝒜 n = ⊤)
    (X : GradedProjective 𝒜) : IsSummandOfSum (shiftsOf (Set.range M)) X := by
  refine isSumThrough_of_mem_entryIdeal hind htop (𝟙 X) fun i j => ?_
  simpa using mul_mul_mem_entryIdeal hM.one_mem (matrix (𝟙 X) i j) 1

variable {c : Fin N}

/-- A faithful layer is a scalar layer for the shifts of the member. -/
lemma isScalarLayer (hM : IsStratified M) (hind : iSupIndep 𝒜) (htop : ⨆ n, 𝒜 n = ⊤)
    (hc : layerAnnihilator M c = ⊥) :
    IsScalarLayer k (shiftsOf (M '' Set.Iio c)) fun d => (shift d).obj (M c) where
  scalar d f := by
    obtain ⟨a, -, ha⟩ := hM.scalar c 0 le_rfl _
      (sub_self d ▸ matrix_mem_endPiece_shift f)
    exact ⟨a, isSumThrough_of_mem_entryIdeal hind htop _ ha⟩
  faithful d r h := by
    rw [← Submodule.mem_bot k, ← hc]
    exact fun i j => mem_entryIdeal_of_isSumThrough h i j
  orthogonal d d' hne f g := by
    refine isSumThrough_of_mem_entryIdeal hind htop _ ?_
    rcases le_or_gt d d' with h | h
    · obtain ⟨a, ha, ha'⟩ := hM.scalar c _ (sub_nonpos.2 h) _ (matrix_mem_endPiece_shift f)
      rw [ha (sub_ne_zero.2 hne)] at ha'
      rw [← Category.id_comp f, Category.assoc]
      exact comp_mem_entryIdeal _ _ fun i j => by simpa using ha' i j
    · obtain ⟨a, ha, ha'⟩ := hM.scalar c _ (sub_nonpos.2 h.le) _ (matrix_mem_endPiece_shift g)
      rw [ha (sub_ne_zero.2 h.ne)] at ha'
      rw [← Category.comp_id g]
      exact comp_mem_entryIdeal _ _ fun i j => by simpa using ha' i j

/-- If every layer is faithful or zero and finitely generated projective modules over the scalars
are stably free, the classes of the faithful layers span the Grothendieck group. -/
theorem span_eq_top (hM : IsStratified M) (hind : iSupIndep 𝒜) (htop : ⨆ n, 𝒜 n = ⊤)
    (hk : ∀ (P : Type w) [AddCommGroup P] [Module k P] [Module.Finite k P]
      [Module.Projective k P], Module.IsStablyFree k P)
    (hdich : ∀ c, layerAnnihilator M c = ⊥ ∨ layerAnnihilator M c = ⊤) :
    Submodule.span (LaurentPolynomial ℤ)
      (Set.range fun c : {c // layerAnnihilator M c = ⊥} => K0.of (M c)) = ⊤ := by
  set G := Submodule.span (LaurentPolynomial ℤ)
    (Set.range fun c : {c // layerAnnihilator M c = ⊥} => K0.of (M c))
  have hlow : ∀ (c : Fin N) Z, shiftsOf (M '' Set.Iio c) Z ↔
      ∃ c' < c, ∃ d, Z = (shift d).obj (M c') := fun c Z => by
    constructor
    · rintro ⟨_, ⟨c', hc', rfl⟩, d, e⟩
      exact ⟨c', hc', d, e⟩
    · rintro ⟨c', hc', d, e⟩
      exact ⟨_, ⟨c', hc', rfl⟩, d, e⟩
  have key : ∀ X : GradedProjective 𝒜, K0.of X ∈ G := fun X => by
    refine SplitK0.of_mem_of_layers (G := G.toAddSubgroup) hk (fun c d => (shift d).obj (M c))
      (fun c => ?_) ((hM.isSummandOfSum hind htop X).mono ?_)
    · rw [← funext fun Z => propext (hlow c Z)]
      rcases hdich c with hc | hc
      · refine .inr ⟨hM.isScalarLayer hind htop hc, fun d => ?_⟩
        show K0.of ((shift d).obj (M c)) ∈ G
        rw [← K0.T_smul_of]
        exact G.smul_mem _ (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)
      · refine .inl fun d => isSumThrough_of_mem_entryIdeal hind htop _ fun i j => ?_
        have h := mem_layerAnnihilator.1 ((Ideal.eq_top_iff_one _).1 hc) i j
        rwa [one_smul] at h
    · rintro Z ⟨_, ⟨c, rfl⟩, d, e⟩
      exact ⟨c, d, e⟩
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact G.zero_mem
  | of X => exact key X
  | neg X hX => exact G.neg_mem hX
  | add a b ha hb => exact G.add_mem ha hb

end IsStratified

end commRing

section field

variable {k : Type w} {A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] {N : ℕ} {M : Fin N → GradedProjective 𝒜}

namespace IsStratified

omit [SetLike.GradedMonoid 𝒜] in
lemma layerAnnihilator_eq_bot_or_top (c : Fin N) :
    layerAnnihilator M c = ⊥ ∨ layerAnnihilator M c = ⊤ :=
  Ideal.eq_bot_or_top _

/-- A faithful layer has an absolutely local summand outside the earlier ones. -/
lemma exists_absolutelyLocal (hM : IsStratified M) (hfin : ∀ n, (𝒜 n).FG) {c : Fin N}
    (hc : layerAnnihilator M c = ⊥) :
    ∃ Z : GradedProjective 𝒜, IsAbsolutelyLocal Z ∧
      ¬(∀ p q, Z.idem p q ∈ entryIdeal (M '' Set.Iio c)) ∧
      ∀ p q, Z.idem p q ∈ entryIdeal {M c} := by
  obtain ⟨n, Y, s, r, hsr, -, hsum, hloc, -⟩ := exists_local_decomposition hfin (M c)
  have : ∃ t, ¬∀ p q, (Y t).idem p q ∈ entryIdeal (M '' Set.Iio c) := by
    by_contra! hall
    have h1 : (1 : k) ∈ layerAnnihilator M c := fun p q => by
      rw [one_smul]
      show matrixHom (M c) (M c) (𝟙 (M c)) p q ∈ _
      rw [← hsum, map_sum, Matrix.sum_apply]
      refine sum_mem fun t _ => ?_
      show matrix (r t ≫ s t) p q ∈ _
      rw [← Category.id_comp (s t)]
      exact comp_mem_entryIdeal _ _ (hall t) p q
    rw [hc, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨t, ht⟩ := this
  have := hloc t
  refine ⟨Y t, ⟨fun e => one_ne_zero (α := End (Y t)) e, fun f => ?_⟩, ht, fun p q => ?_⟩
  · obtain ⟨a, -, ha⟩ := hM.scalar c 0 le_rfl _ (matrix_mem_endPiece (End.of (r t ≫ f ≫ s t)))
    refine ⟨a, ?_⟩
    have hmem : ∀ p q, matrix (f - algebraMap k (End (Y t)) a) p q ∈
        entryIdeal (M '' Set.Iio c) := by
      have e : f - algebraMap k (End (Y t)) a =
          s t ≫ (r t ≫ f ≫ s t - a • 𝟙 (M c)) ≫ r t := by
        rw [Algebra.algebraMap_eq_smul_one]
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
          Linear.smul_comp, Category.assoc, Category.id_comp, hsr, Category.comp_id,
          reassoc_of% hsr t]
        rfl
      rw [e]
      exact comp_mem_entryIdeal _ _ ha
    have := finiteDimensional_hom hfin (Y t) (Y t)
    have : FiniteDimensional k (End (Y t)) := this
    refine (isUnit_or_isNilpotent (k := k) (fun e he => ?_) _).resolve_left fun hu => ht ?_
    · rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel e 1) with hu | hu
      · exact .inr (hu.mul_eq_left.1 he)
      · exact .inl (hu.mul_right_eq_zero.1 (by rw [sub_mul, one_mul, he.eq, sub_self]))
    · obtain ⟨w, hw⟩ := hu.exists_right_inv
      intro p q
      have h := comp_mem_entryIdeal (W := Y t) w (g := f - algebraMap k (End (Y t)) a)
        (𝟙 (Y t)) hmem p q
      rw [Category.comp_id] at h
      rw [show w ≫ (f - algebraMap k (End (Y t)) a) = 𝟙 (Y t) from hw] at h
      exact h
  · have h := comp_mem_entryIdeal (s t) (r t) (g := 𝟙 (M c))
      (fun i j => idem_mem_entryIdeal (Set.mem_singleton _) i j) p q
    rwa [Category.id_comp, hsr] at h

/-- Over a field, with homogeneous parts finite dimensional and bounded below, the classes of the
faithful layers are independent. -/
theorem linearIndependent (hM : IsStratified M) (hind : iSupIndep 𝒜) (htop : ⨆ n, 𝒜 n = ⊤)
    (hfin : ∀ n, (𝒜 n).FG) (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥) :
    LinearIndependent (LaurentPolynomial ℤ)
      fun c : {c // layerAnnihilator M c = ⊥} => K0.of (M c) := by
  classical
  choose Z hZ hout hin using fun c : {c // layerAnnihilator M c = ⊥} =>
    hM.exists_absolutelyLocal hfin c.2
  refine linearIndependent_of_span_eq_top (hM.span_eq_top hind htop (fun P _ _ _ _ => inferInstance)
    layerAnnihilator_eq_bot_or_top) (linearIndependent_of hfin hbdd hZ fun a b n he => ?_)
  obtain ⟨e⟩ := he
  have hlt : ∀ {a b : {c // layerAnnihilator M c = ⊥}}, a < b → ∀ p q,
      (Z a).idem p q ∈ entryIdeal (M '' Set.Iio b.1) := fun {a b} h p q =>
    entryIdeal_mono (Set.singleton_subset_iff.2
      (Set.mem_image_of_mem M (Set.mem_Iio.2 (Subtype.coe_lt_coe.2 h)))) (hin a p q)
  rcases lt_trichotomy a b with h | h | h
  · refine absurd (fun p q => ?_) (hout b)
    have hmem := comp_mem_entryIdeal e.inv e.hom (g := 𝟙 ((shift n).obj (Z a))) (hlt h) p q
    rw [Category.id_comp, e.inv_hom_id] at hmem
    exact hmem
  · exact h
  · refine absurd (fun p q => ?_) (hout a)
    have hmem := comp_mem_entryIdeal e.hom e.inv (g := 𝟙 (Z b)) (hlt h) p q
    rw [Category.id_comp, e.hom_inv_id] at hmem
    exact hmem

/-- Over a field the Grothendieck group has rank the number of faithful layers. -/
theorem finrank_K0 (hM : IsStratified M) (hind : iSupIndep 𝒜) (htop : ⨆ n, 𝒜 n = ⊤)
    (hfin : ∀ n, (𝒜 n).FG) (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥) :
    Module.finrank (LaurentPolynomial ℤ) (K0 𝒜) =
      Nat.card {c // layerAnnihilator M c = ⊥} := by
  classical
  rw [Module.finrank_eq_card_basis (Module.Basis.mk (hM.linearIndependent hind htop hfin hbdd)
    (hM.span_eq_top hind htop (fun P _ _ _ _ => inferInstance)
      layerAnnihilator_eq_bot_or_top).ge), Nat.card_eq_fintype_card]

end IsStratified

end field

end GradedProjective

end Canon

end
