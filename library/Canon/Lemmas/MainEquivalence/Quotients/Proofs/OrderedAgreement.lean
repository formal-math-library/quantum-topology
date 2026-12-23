import Canon.Lemmas.MainEquivalence.Centre.Proofs.AffineUnions
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.LocalAgreement
import Canon.Lemmas.MainEquivalence.Quotients.SmoothFactors

/-!
# Crystals that agree smooth locally on the ordered zeros of a section

Crystals on a smooth affine scheme that agree smooth locally have equal powers, also if it is not
connected: crystals on a finite disjoint union are known on the parts.  If they only agree on the
scheme of ordered zeros of a section, or on a base change of it, then they still have equal powers.

## Main results

* `MainEquivalence.eq_of_alongMap_evalAlgHom`: crystals on finite disjoint unions.
* `MainEquivalence.pow_card_eq_one_of_isPullback`: base changes of finite covers with an action.
* `MainEquivalence.AgreeLocally.exists_pow_eq_of_smooth`: smooth affine schemes.
* `MainEquivalence.SectionOfLine.IsOrderedZeros.exists_pow_eq_of_agreeLocally`: ordered zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open LanglandsSpectral
open SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (schemeDeRham SheafClasses pullbackClass sheafClass)
open DerivedGeometry.ClassicalPrestack (ofFunctorMap deRhamMap)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals on the spectrum and on the functor of an algebra. -/
theorem bijective_pullbackClass_toSpec (R : CommAlgCat.{u} k) :
    Function.Bijective (pullbackClass (deRhamMap (toSpec R))) :=
  have := isIso_deRhamMap_toSpec R
  SatakeTheory.bijective_pullbackClass (Prestack.isPointwiseEquivalence_of_isIso _)

/-- The pullback of crystals on spectra. -/
theorem alongMap_toSpec {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (l : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op R)))) :
    alongMap f (pullbackClass (deRhamMap (toSpec R)) l) = pullbackClass (deRhamMap (toSpec S))
      (pullbackClass ((schemeDeRham k).map ((algSpec (.of k)).map f.op)) l) :=
  (Prestack.pullbackClass_pullbackClass _ _ l).trans ((congrArg (fun f => pullbackClass f l)
    (deRhamMap_comp_toSpec f)).trans (Prestack.pullbackClass_pullbackClass _ _ l).symm)

section Products

variable {Γ : Type u} [Finite Γ] {A : Γ → Type u} [∀ γ, CommRing (A γ)] [∀ γ, Algebra k (A γ)]

/-- **Crystals on a finite disjoint union of affine schemes** are isomorphic if they are so on the
parts. -/
theorem nonempty_iso_of_evalAlgHom {M N : AlgSheaves (deRhamSpec k) (∀ γ, A γ)}
    (h : ∀ γ, Nonempty ((algHomPullback (deRhamSpec k) (Pi.evalAlgHom k A γ)).obj M ≅
      (algHomPullback (deRhamSpec k) (Pi.evalAlgHom k A γ)).obj N)) : Nonempty (M ≅ N) := by
  have hb := bijective_map_evalAlgHom (k := k) A
  obtain ⟨f, hf⟩ := (hb M N).2 fun γ => (h γ).some.hom
  obtain ⟨g, hg⟩ := (hb N M).2 fun γ => (h γ).some.inv
  refine ⟨⟨f, g, (hb _ _).1 (funext fun γ => ?_), (hb _ _).1 (funext fun γ => ?_)⟩⟩
  · exact (Functor.map_comp _ _ _).trans ((congrArg₂ _ (congrFun hf γ) (congrFun hg γ)).trans
      ((Iso.hom_inv_id _).trans (CategoryTheory.Functor.map_id _ _).symm))
  · exact (Functor.map_comp _ _ _).trans ((congrArg₂ _ (congrFun hg γ) (congrFun hf γ)).trans
      ((Iso.inv_hom_id _).trans (CategoryTheory.Functor.map_id _ _).symm))

/-- The classes of crystals on a finite product of algebras are known on the factors. -/
theorem eq_of_alongMap_evalAlgHom {c d : SheafClasses (affineBase (.of k (∀ γ, A γ))).deRham}
    (h : ∀ γ, alongMap (CommAlgCat.ofHom (Pi.evalAlgHom k A γ)) c =
      alongMap (CommAlgCat.ofHom (Pi.evalAlgHom k A γ)) d) : c = d := by
  obtain ⟨c, rfl⟩ := (bijective_pullbackClass_toSpec _).2 c
  obtain ⟨d, rfl⟩ := (bijective_pullbackClass_toSpec _).2 d
  obtain ⟨x, rfl⟩ := Prestack.exists_sheafClass_eq c
  obtain ⟨y, rfl⟩ := Prestack.exists_sheafClass_eq d
  refine congrArg _ (Prestack.sheafClass_eq_iff.2 (nonempty_iso_of_evalAlgHom fun γ => ?_))
  let q := (schemeDeRham k).map ((algSpec (.of k)).map (CommAlgCat.ofHom (Pi.evalAlgHom k A γ)).op)
  exact Prestack.sheafClass_eq_iff.1 ((Prestack.pullbackClass_sheafClass q x).symm.trans
    (((bijective_pullbackClass_toSpec _).1 ((alongMap_toSpec _ _).symm.trans
      ((h γ).trans (alongMap_toSpec _ _)))).trans (Prestack.pullbackClass_sheafClass q y)))

end Products

/-- **Crystals that are trivial on a base change of a finite cover** on which a group acts
transitively over the base have finite order. -/
theorem pow_card_eq_one_of_isPullback {T S T' S' : Over (Spec (CommRingCat.of k))} {q : T ⟶ S}
    {q' : T' ⟶ S'} {t : T' ⟶ T} {s : S' ⟶ S} (h : IsPullback t q' q s) [IsFinite q.left]
    (hS : IsSeparatedFiniteType S') {G : Type*} [Group G] [Finite G] {a : G → (T ⟶ T)}
    (ha : ∀ v w, a v ≫ a w = a (v * w)) (haq : ∀ w, a w ≫ q = q)
    (hq : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ S),
        ∃ x, x ≫ q = y ∧ ∀ x', x' ≫ q = y → ∃ w, x ≫ a w = x')
    {l : SheafClasses ((schemeDeRham k).obj S')}
    (hl : pullbackClass ((schemeDeRham k).map q') l = 1) : l ^ Nat.card G = 1 := by
  have : IsFinite q'.left := MorphismProperty.of_isPullback (h.map (Over.forget _)) ‹_›
  choose b hb hb' using fun w => h.exists_lift (t ≫ a w) q' (by rw [Category.assoc, haq, h.w])
  refine pow_card_eq_one_of_isFinite hS (fun v w => h.hom_ext ?_ ?_) hb' (fun K _ _ _ y => ?_) hl
  · rw [Category.assoc, hb, reassoc_of% (hb v), hb, ha]
  · rw [Category.assoc, hb', hb', hb']
  · obtain ⟨x, hx, hx'⟩ := hq K (y ≫ s)
    refine ⟨h.lift x y hx, h.lift_snd _ _ _, fun x' h' => ?_⟩
    obtain ⟨w, hw⟩ := hx' (x' ≫ t) (by rw [Category.assoc, h.w, reassoc_of% h'])
    refine ⟨w, h.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hb, h.lift_fst_assoc, hw]
    · rw [Category.assoc, hb', h.lift_snd, h']

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Crystals on a smooth affine scheme that agree smooth locally** have equal powers if one of
them is invertible. -/
theorem AgreeLocally.exists_pow_eq_of_smooth {B : CommAlgCat.{u} k} [Algebra.Smooth k B]
    {c d : SheafClasses (affineBase B).deRham} (h : AgreeLocally c d) (hd : IsUnit d) :
    ∃ m ≠ 0, c ^ m = d ^ m := by
  obtain ⟨s, hs, hA, ⟨e⟩⟩ := Algebra.Smooth.exists_algEquiv_pi k (B := B)
  have := hs.fintype
  let φ : B ≅ .of k (∀ p : s, B ⧸ p.1) := CommAlgCat.isoMk e
  let q (p : s) := CommAlgCat.ofHom (Pi.evalAlgHom k (fun p : s => B ⧸ p.1) p)
  have key (p : s) : ∃ m ≠ 0, alongMap (q p) (alongMap φ.hom c) ^ m =
      alongMap (q p) (alongMap φ.hom d) ^ m :=
    have : IsDomain (B ⧸ p.1) := (hA p).1
    have : Algebra.Smooth k (B ⧸ p.1) := (hA p).2
    ((h.map φ.hom).map (q p)).exists_pow_eq ((hd.map _).map _)
  choose m hm hm' using key
  have hφ : Function.Injective (alongMap φ.hom) :=
    (SatakeTheory.bijective_pullbackClass (Prestack.isPointwiseEquivalence_of_isIso
      ((coyoneda ⋙ functorDeRham k).map φ.hom.op))).1
  refine ⟨∏ p, m p, Finset.prod_ne_zero_iff.2 fun p _ => hm p,
    hφ (eq_of_alongMap_evalAlgHom fun p => ?_)⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ p)
  rw [map_pow, map_pow, map_pow, map_pow, hr, pow_mul, pow_mul, hm']

/-- **Crystals that agree smooth locally on the ordered zeros** of a section have equal powers if
one of them is invertible. -/
theorem SectionOfLine.IsOrderedZeros.exists_pow_eq_of_agreeLocally
    {X S T : Over (Spec (.of k))} {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L}
    {ι : Type*} [Fintype ι] {p : T ⟶ S} {y : ι → (T ⟶ X)} {a : Equiv.Perm ι → (T ⟶ T)}
    (h : s.IsOrderedZeros p y a) {A C : CommAlgCat.{u} k} [Algebra.FiniteType k A]
    [Algebra.Smooth k C] {f : A ⟶ C} {t : (algSpec (.of k)).obj (op C) ⟶ T}
    {g : (algSpec (.of k)).obj (op A) ⟶ S} (hf : IsPullback t ((algSpec (.of k)).map f.op) p g)
    {c d : SheafClasses (affineBase A).deRham} (hd : IsUnit d)
    (hcd : AgreeLocally (alongMap f c) (alongMap f d)) : ∃ m ≠ 0, c ^ m = d ^ m := by
  have := h.isFinite
  have hA : IsSeparatedFiniteType ((algSpec (.of k)).obj (op A)) :=
    ⟨isSeparated_algSpec A, locallyOfFiniteType_algSpec A,
      inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k A))))⟩
  obtain ⟨d, rfl⟩ := hd
  obtain ⟨m, hm, h₁⟩ := hcd.exists_pow_eq_of_smooth (d.isUnit.map _)
  obtain ⟨l, hl⟩ := (bijective_pullbackClass_toSpec A).2 ((c * d⁻¹.1) ^ m)
  have h₂ : alongMap f ((c * d⁻¹.1) ^ m) = 1 := by
    rw [map_pow, map_mul, mul_pow, h₁, ← mul_pow, ← map_mul, d.mul_inv, map_one, one_pow]
  have h₃ := pow_card_eq_one_of_isPullback (l := l) hf hA h.comp_mul h.comp_proj h.exists_perm
    ((bijective_pullbackClass_toSpec C).1
      ((alongMap_toSpec f l).symm.trans ((congrArg _ hl).trans (h₂.trans (map_one _).symm))))
  refine ⟨m * Nat.card (Equiv.Perm ι), mul_ne_zero hm Nat.card_pos.ne', ?_⟩
  have h₄ : (c * d⁻¹.1) ^ (m * Nat.card (Equiv.Perm ι)) = 1 := by
    rw [pow_mul, ← hl, ← map_pow]
    exact (congrArg _ h₃).trans (map_one _)
  rwa [mul_pow, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_eq_one] at h₄

end MainEquivalence
