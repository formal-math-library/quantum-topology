import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations

/-!
# Points of cut-out loci

Among the points over reduced algebras under a given point where finitely many functions vanish
there is a first one.  So the locus that belongs to a cut-out locus consists of the points that
avoid it, and a set of points that is cut out among the points of a cut-out locus is cut out among
all points.

## Main results

* `LanglandsTheory.Kashiwara.exists_zeroPoint`: the first point.
* `LanglandsTheory.Kashiwara.CutOut.mem_open_iff`: points that avoid a cut-out locus.
* `LanglandsTheory.Kashiwara.CutOut.image`: cut-out loci of cut-out loci.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace LanglandsTheory.Kashiwara

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} {a : W.obj}

/-- **The first point** over a reduced algebra under a given one where finitely many functions
vanish, over a quotient. -/
theorem exists_zeroPoint (a : W.obj) (t : Finset (W.p.obj a)) :
    ∃ (c : W.obj) (χ : a ⟶ c), IsReduced (W.p.obj c) ∧ Function.Surjective (W.p.map χ).hom ∧
      (∀ x, (W.p.map χ).hom x = 0 ↔ x ∈ (Ideal.span (t : Set (W.p.obj a))).radical) ∧
        ∀ (b : W.obj) (φ : a ⟶ b), IsReduced (W.p.obj b) →
          (∀ x ∈ t, (W.p.map φ).hom x = 0) → ∃ ψ : c ⟶ b, χ ≫ ψ = φ := by
  let I : Ideal (W.p.obj a) := (Ideal.span (t : Set (W.p.obj a))).radical
  let π := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  obtain ⟨c, χ, hχ⟩ := W.exists_lift a π
  have hc := IsHomLift.codomain_eq W.p π χ
  have h := IsHomLift.fac' W.p π χ
  rw [eqToHom_refl, Category.id_comp] at h
  have hbij := ConcreteCategory.bijective_of_isIso (eqToHom hc.symm)
  refine ⟨c, χ, hc ▸ (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _),
    h ▸ hbij.2.comp Ideal.Quotient.mk_surjective, fun x => h ▸ Iff.trans
      ⟨fun hx => hbij.1 (hx.trans (map_zero _).symm),
        fun hx => (congrArg (eqToHom hc.symm).hom hx).trans (map_zero _)⟩
      Ideal.Quotient.eq_zero_iff_mem, fun b φ hb hφ => ?_⟩
  have hI : ∀ x ∈ I, (W.p.map φ).hom x = 0 := fun x ⟨n, hn⟩ =>
    IsNilpotent.eq_zero ⟨n, (map_pow _ _ _).symm.trans
      ((Ideal.span_le.2 hφ : _ ≤ RingHom.ker (W.p.map φ).hom) hn)⟩
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := W.existsUnique_factor χ φ
    (eqToHom hc ≫ CommAlgCat.ofHom (Ideal.Quotient.liftₐ I (W.p.map φ).hom hI)) (by
      rw [h, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rfl)
  exact ⟨ψ, hψ⟩

/-- Functions that do not generate the unit ideal vanish at a point over a non-zero reduced
algebra. -/
theorem exists_hom_of_span_ne_top {t : Finset (W.p.obj a)}
    (ht : Ideal.span (t : Set (W.p.obj a)) ≠ ⊤) : ∃ (c : W.obj) (χ : a ⟶ c),
      IsReduced (W.p.obj c) ∧ Nontrivial (W.p.obj c) ∧ ∀ x ∈ t, (W.p.map χ).hom x = 0 := by
  obtain ⟨c, χ, hc, -, hχ, -⟩ := exists_zeroPoint a t
  refine ⟨c, χ, hc, nontrivial_of_ne 1 0 fun h => ht (Ideal.radical_eq_top.1 <|
    (Ideal.eq_top_iff_one _).2 ((hχ 1).1 ((map_one _).trans h))),
    fun x hx => (hχ x).2 (Ideal.le_radical (Ideal.subset_span hx))⟩

/-- Points that avoid a set avoid it over reduced algebras. -/
theorem mem_avoiding_iff {V : Set W.obj} (hV : ∀ {a b : W.obj}, (a ⟶ b) → a ∈ V → b ∈ V) :
    a ∈ avoiding W V ↔
      ∀ c, (a ⟶ c) → IsReduced (W.p.obj c) → Nontrivial (W.p.obj c) → c ∉ V := by
  refine ⟨fun h c f _ => h c f, fun h b f hb hbV => ?_⟩
  obtain ⟨c, χ, hc, hc', -⟩ := exists_hom_of_span_ne_top (a := b) (t := ∅) (by simp)
  exact h c (f ≫ χ) hc hc' (hV χ hbV)

namespace CutOut

variable {S O : Set W.obj}

/-- **The points over reduced algebras in the locus of a cut-out locus** are those that avoid it. -/
theorem mem_open_iff (h : CutOut W S O) (ha : IsReduced (W.p.obj a)) : a ∈ O ↔
    ∀ c, (a ⟶ c) → IsReduced (W.p.obj c) → Nontrivial (W.p.obj c) → c ∉ S := by
  obtain ⟨t, ht⟩ := h a ha
  have hO := (ht a (𝟙 a) ha).2
  rw [W.p.map_id, show (𝟙 (W.p.obj a) : _ ⟶ _).hom '' (t : Set (W.p.obj a)) = t from
    Set.image_id _] at hO
  refine ⟨fun haO c f hc hc' hcS => ?_, fun h' => hO.2 ?_⟩
  · have h1 : Ideal.span (t : Set (W.p.obj a)) ≤ RingHom.ker (W.p.map f).hom :=
      Ideal.span_le.2 ((ht c f hc).1.1 hcS)
    exact one_ne_zero ((map_one _).symm.trans (h1 (hO.1 haO ▸ Submodule.mem_top)))
  · by_contra hne
    obtain ⟨c, χ, hc, hc', hχ⟩ := exists_hom_of_span_ne_top hne
    exact h' c χ hc hc' ((ht c χ hc).1.2 hχ)

variable {P : ObjectProperty W.obj} {hP : ∀ {a b : W.obj}, (a ⟶ b) → P a → P b}
  {Q Q' : Set (restrictPoints W P hP).obj}

/-- **Cut-out loci of cut-out loci** are cut out. -/
theorem image (h : CutOut W {a | P a} O) (hQ : CutOut (restrictPoints W P hP) Q Q')
    (hQ₁ : ∀ {a b : (restrictPoints W P hP).obj}, (a ⟶ b) → a ∈ Q → b ∈ Q) :
    CutOut W (P.ι.obj '' Q) (avoiding W (P.ι.obj '' Q)) := by
  classical
  refine cutOut_avoiding_of_isReduced ?_ fun a ha => ?_
  · rintro _ c φ ⟨b, hb, rfl⟩
    exact ⟨⟨c, hP φ b.property⟩, hQ₁ (P.homMk φ) hb, rfl⟩
  · obtain ⟨t, ht⟩ := h a ha
    obtain ⟨c, χ, hc, hχ, h0, hf⟩ := exists_zeroPoint a t
    have hPc : P c := (ht c χ hc).1.2 fun x hx =>
      (h0 x).2 (Ideal.le_radical (Ideal.subset_span hx))
    obtain ⟨s, hs⟩ : ∃ s : Finset (W.p.obj c), ∀ (b : W.obj) (hPb : P b) (ψ : c ⟶ b),
        IsReduced (W.p.obj b) → ((⟨b, hPb⟩ : P.FullSubcategory) ∈ Q ↔
          ∀ x ∈ s, (W.p.map ψ).hom x = 0) :=
      (hQ ⟨c, hPc⟩ hc).imp fun s hs b hPb ψ hb => (hs ⟨b, hPb⟩ (P.homMk ψ) hb).1
    refine ⟨t ∪ s.image (Function.surjInv hχ), fun b φ hb => ?_⟩
    have key (h1 : ∀ x ∈ t, (W.p.map φ).hom x = 0) (hPb : P b) :
        (⟨b, hPb⟩ : P.FullSubcategory) ∈ Q ↔
          ∀ x ∈ s.image (Function.surjInv hχ), (W.p.map φ).hom x = 0 := by
      obtain ⟨ψ, rfl⟩ := hf _ φ hb h1
      rw [hs b hPb ψ hb, Finset.forall_mem_image, W.p.map_comp]
      exact forall₂_congr fun x _ => iff_of_eq (congrArg (fun y => (W.p.map ψ).hom y = 0)
        (Function.surjInv_eq hχ x).symm)
    rw [Finset.forall_mem_union]
    constructor
    · rintro ⟨b, hb', rfl⟩
      have h1 := (ht b.obj φ hb).1.1 b.property
      exact ⟨h1, (key h1 b.property).1 hb'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨b, (ht b φ hb).1.2 h1⟩, (key h1 _).2 h2, rfl⟩

end CutOut

end LanglandsTheory.Kashiwara
