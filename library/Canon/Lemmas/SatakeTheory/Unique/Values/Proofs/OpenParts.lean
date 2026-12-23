import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn
import Canon.Lemmas.SatakeTheory.Unique.Values.TriangulatedGluing

/-!
# Gluing classes of sheaves over two open parts

The direct image of sheaves along an affine monomorphism is fully faithful, and on restrictions it
is the tensor product with the direct image of the structure sheaf.  Let two such parts of `B` cover
a prestack `Z` over `B`.  If a sheaf on `Z` is over both parts the product of a given one with the
pullback of a class, if the two classes agree over the intersection, and if the automorphisms of the
sheaf there extend, then it is such a product with a class of `B`.

## Main definitions and results

* `SatakeTheory.IsOpenPart j q`: restriction along `j` is the tensor product with the class `q`.
* `SatakeTheory.exists_isOpenPart`: affine monomorphisms and their base changes.
* `SatakeTheory.exists_gluedClass_of_parts`: gluing.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry InfinityCat InfinityFoundations
open DerivedGeometry.Prestack
open Pretriangulated (Triangle)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {U B Y Z : Prestack k}

/-- Sheaves on `Y` are a part of those on `Z`, and restriction to the part is tensoring with sheaves
of the class `q`. -/
def IsOpenPart (j : Y ⟶ Z) (q : SheafClasses Z) : Prop :=
  ∃ (R : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Z)) (_ : sheafPullback j ⊣ R), R.Full ∧ R.Faithful ∧
    ∀ M, sheafClass (R.obj ((sheafPullback j).obj M)).as.as = q * sheafClass M.as.as

namespace IsOpenPart

variable {j : Y ⟶ Z} {q : SheafClasses Z} (h : IsOpenPart j q)

include h

/-- Products with `q` depend only on the restriction. -/
theorem mul_eq {m m' : SheafClasses Z} (e : pullbackClass j m = pullbackClass j m') :
    q * m = q * m' := by
  obtain ⟨R, -, -, -, hR⟩ := h
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq m
  obtain ⟨M', rfl⟩ := exists_sheafClass_eq m'
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at e
  obtain ⟨i⟩ := sheafClass_eq_iff.1 e
  exact (hR (hoObj M)).symm.trans ((sheafClass_eq_iff.2 ⟨R.mapIso i⟩).trans (hR (hoObj M')))

/-- Sheaves map to their products with `q`, by a map that restricts to an isomorphism. -/
theorem exists_hom {M L : qcohHo.obj (op Z)} (e : sheafClass L.as.as = q * sheafClass M.as.as) :
    ∃ f : M ⟶ L, IsIso ((sheafPullback j).map f) := by
  obtain ⟨R, adj, _, _, hR⟩ := h
  obtain ⟨i⟩ : Nonempty (L ≅ R.obj ((sheafPullback j).obj M)) :=
    sheafClass_eq_iff.1 (e.trans (hR M).symm)
  exact ⟨adj.unit.app M ≫ i.inv, adj.isIso_map_unit_comp i⟩

/-- Maps to products with `q` are those of the restrictions. -/
theorem bijective_map {m : SheafClasses Z} (M : qcohHo.obj (op Z)) {L : qcohHo.obj (op Z)}
    (e : sheafClass L.as.as = q * m) :
    Function.Bijective ((sheafPullback j).map : (M ⟶ L) → _) := by
  obtain ⟨R, adj, _, _, hR⟩ := h
  obtain ⟨N, rfl⟩ := exists_sheafClass_eq m
  obtain ⟨i⟩ : Nonempty (L ≅ R.obj ((sheafPullback j).obj (hoObj N))) :=
    sheafClass_eq_iff.1 (e.trans (hR (hoObj N)).symm)
  exact adj.bijective_map_of_iso i M

/-- The class `q` restricts to that of the structure sheaf. -/
theorem pullbackClass_eq_one : pullbackClass j q = 1 := by
  obtain ⟨R, adj, _, _, hR⟩ := h
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (1 : SheafClasses Z)
  have hc : IsIso adj.counit := inferInstance
  refine (congrArg (pullbackClass j) ((hR (hoObj M)).trans
    ((congrArg (q * ·) hM).trans (mul_one q))).symm).trans ((pullbackClass_sheafClass j _).trans ?_)
  exact (sheafClass_eq_iff.2 ⟨(asIso adj.counit).app _⟩).trans
    ((pullbackClass_sheafClass j M).symm.trans ((congrArg _ hM).trans (map_one _)))

/-- Products with the classes of two parts depend only on the restriction to their intersection. -/
theorem mul_mul_eq {V : Prestack k} {t : V ⟶ Y} {q' : SheafClasses Z}
    (ht : IsOpenPart t (pullbackClass j q')) {m m' : SheafClasses Z}
    (e : pullbackClass (t ≫ j) m = pullbackClass (t ≫ j) m') : q' * q * m = q' * q * m' := by
  rw [mul_comm q', mul_assoc, mul_assoc]
  refine h.mul_eq ?_
  rw [map_mul, map_mul]
  refine ht.mul_eq ?_
  rwa [pullbackClass_pullbackClass, pullbackClass_pullbackClass]

end IsOpenPart

/-- **Affine monomorphisms are open parts**, and so are their base changes. -/
theorem exists_isOpenPart (p : U ⟶ B) (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) (hm : Mono (Hom.points p)) :
    ∃ q : SheafClasses B, IsOpenPart p q ∧ ∀ {Y Z : Prestack k} (f : Z ⟶ B) {a : Y ⟶ U} {j : Y ⟶ Z},
      a ≫ p = j ≫ f →
        IsPullback (Hom.points a) (Hom.points j) (Hom.points p) (Hom.points f) →
          IsOpenPart j (pullbackClass f q) := by
  obtain ⟨push, -, h⟩ := exists_pushClass p hp ha hm
  have key {Y Z : Prestack k} (f : Z ⟶ B) {a : Y ⟶ U} {j : Y ⟶ Z} (w : a ≫ p = j ≫ f)
      (hsq : IsPullback (Hom.points a) (Hom.points j) (Hom.points p) (Hom.points f)) :
      IsOpenPart j (pullbackClass f (push 1)) := by
    obtain ⟨R, adj, hR, hR', h⟩ := h f w hsq
    exact ⟨R, adj, hR, hR', fun M => h 1 M.as.as _
      ((pullbackClass_sheafClass j M.as.as).symm.trans ((one_mul _).symm.trans
        (congrArg (· * _) (map_one (pullbackClass a)).symm)))⟩
  refine ⟨push 1, ?_, key⟩
  have h₁ := key (𝟙 B) (a := 𝟙 U) ((Category.id_comp p).trans (Category.comp_id p).symm)
    (IsPullback.id_horiz (Hom.points p))
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (push 1)
  rw [← hx, pullbackClass_sheafClass, underlyingPullback_id] at h₁
  exact hx ▸ (h₁ : IsOpenPart p (sheafClass x))

/-- Pullback and tensoring with a class is exact. -/
theorem exists_isTriangulated_line [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
    [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
    [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
    [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
    [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
    (hψ : ∀ T : Prestack k,
      letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
      ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op T)),
          K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
    (f : Z ⟶ B) (c : SheafClasses Z) :
    ∃ _ : (sheafPullback f ⋙ Tori.tensorClass c).CommShift ℤ,
      (sheafPullback f ⋙ Tori.tensorClass c).IsTriangulated := by
  have := quasicategory_dgAlgebra k
  have hS := fun T : Prestack k => isStableCategory_qcoh T
  have := fun T => (hS T).quasicategory
  let _ : ∀ T : Prestack k, HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH
  let _ : ∀ T : Prestack k, Preadditive (hoFunctor.obj (QCoh T : SSet.{u + 1})) := iP
  have : ∀ T : Prestack k, HasZeroObject (hoFunctor.obj (QCoh T : SSet.{u + 1})) := iZ
  have : ∀ (T : Prestack k) (n : ℤ),
    (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) n).Additive := iA
  let _ : ∀ T : Prestack k, Pretriangulated (hoFunctor.obj (QCoh T : SSet.{u + 1})) := iT
  choose ψ hdist using hψ
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let K := (exists_sheafClass_eq c).choose
  let T := (FoundationalLemmas.exists_isTensorProduct (qcohMonoidal hq Z)).choose
  have hT := (preservesColimitsInEachVariable_qcoh_of_field hq Z
    (FoundationalLemmas.exists_isTensorProduct (qcohMonoidal hq Z)).choose_spec).1 K
  obtain ⟨h, h'⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh B : SSet.{u + 1})) (D := (QCoh Z : SSet.{u + 1}))
    (F := underlyingPullback f ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const K) ≫ T)
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field f)
      hT) (hS Z).exists_zero (ψ B) (ψ Z) (hS B).exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh B) fun _ => inferInstance) (hdist B)
    (hdist Z)
  have e : sheafPullback f ⋙ Tori.tensorClass c = (hoFunctor.map (underlyingPullback f ≫
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const K) ≫ T)).toFunctor :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
  rw [e]
  exact ⟨h, h'⟩

/-- **Gluing a class over two parts.**  A sheaf `M` that is over the first part the product of `N`
with `c` and over the second that with `c'` is the product of `N` with a class that restricts to
both, if `c` and `c'` agree over the intersection and the automorphisms of `M` there extend. -/
theorem exists_gluedClass_of_parts {U₁ U₂ Y₁ Y₂ : Prestack k} {i₁ : U₁ ⟶ B} {i₂ : U₂ ⟶ B}
    {q₁ q₂ q : SheafClasses B} (h₁ : IsOpenPart i₁ q₁) (h₂ : IsOpenPart i₂ q₂) (f : Z ⟶ B)
    {j₁ : Y₁ ⟶ Z} {j₂ : Y₂ ⟶ Z} {j : Y ⟶ Z} {a₁ : Y₁ ⟶ U₁} {a₂ : Y₂ ⟶ U₂}
    (w₁ : j₁ ≫ f = a₁ ≫ i₁) (w₂ : j₂ ≫ f = a₂ ≫ i₂) (hj₁ : IsOpenPart j₁ (pullbackClass f q₁))
    (hj₂ : IsOpenPart j₂ (pullbackClass f q₂)) (hj : IsOpenPart j (pullbackClass f q))
    (hq : q * (q₁ * q₂) = q₁ * q₂) {t₁ : Y ⟶ Y₁} {t₂ : Y ⟶ Y₂} (ht₁ : t₁ ≫ j₁ = j)
    (ht₂ : t₂ ≫ j₂ = j)
    (hz : ∀ K : qcohHo.obj (op Z), IsZero ((sheafPullback j₁).obj K) →
      IsZero ((sheafPullback j₂).obj K) → IsZero K)
    {M N : qcohHo.obj (op Z)} {c c' : SheafClasses B}
    (hc₁ : pullbackClass j₁ (sheafClass M.as.as) =
      pullbackClass j₁ (pullbackClass f c * sheafClass N.as.as))
    (hc₂ : pullbackClass j₂ (sheafClass M.as.as) =
      pullbackClass j₂ (pullbackClass f c' * sheafClass N.as.as))
    (hc : q₁ * q₂ * c = q₁ * q₂ * c')
    (haut : ∀ a : (sheafPullback j).obj M ≅ (sheafPullback j).obj M,
      ∃ b : M ≅ M, (sheafPullback j).mapIso b = a) :
    ∃ c₀, pullbackClass i₁ c₀ = pullbackClass i₁ c ∧ pullbackClass i₂ c₀ = pullbackClass i₂ c' ∧
      sheafClass M.as.as = pullbackClass f c₀ * sheafClass N.as.as := by
  obtain ⟨iH, iP, iZ, iA, iT, iC, -, iE, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  let Φ := sheafPullback f ⋙ Tori.tensorClass (sheafClass N.as.as)
  obtain ⟨_, _⟩ := exists_isTriangulated_line hψ f (sheafClass N.as.as)
  have hΦ (E : qcohHo.obj (op B)) : sheafClass (Φ.obj E).as.as =
      pullbackClass f (sheafClass E.as.as) * sheafClass N.as.as := by
    obtain ⟨x, hx⟩ := exists_sheafClass_eq
      (pullbackClass f (sheafClass E.as.as) * sheafClass N.as.as)
    exact (sheafClass_eq_iff.2 (Tori.nonempty_tensorClass_obj_iso (hx.trans (congrArg (· * _)
      (pullbackClass_sheafClass f E.as.as))))).trans hx
  have hobj (m : SheafClasses B) : ∃ E : qcohHo.obj (op B), sheafClass E.as.as = m :=
    (exists_sheafClass_eq m).imp' hoObj fun _ h => h
  obtain ⟨E, hE⟩ := hobj (q₁ * c)
  obtain ⟨E', hE'⟩ := hobj (q₂ * c')
  obtain ⟨D, hD⟩ := hobj (q₁ * q₂ * c)
  obtain ⟨d, hd⟩ := h₂.exists_hom (M := E) (L := D) (by rw [hD, hE, mul_comm q₁, mul_assoc])
  obtain ⟨d', hd'⟩ := h₁.exists_hom (M := E') (L := D) (by rw [hD, hc, hE', mul_assoc])
  obtain ⟨a, ha⟩ := hj₁.exists_hom (M := M) (L := Φ.obj E) (by
    rw [hΦ, hE, map_mul, mul_assoc, hj₁.mul_eq hc₁])
  obtain ⟨a', ha'⟩ := hj₂.exists_hom (M := M) (L := Φ.obj E') (by
    rw [hΦ, hE', map_mul, mul_assoc, hj₂.mul_eq hc₂])
  have hd₂ : IsIso ((sheafPullback j₂).map (Φ.map d)) := by
    obtain ⟨θ⟩ := Tori.nonempty_line_comp_sheafPullback_iso w₂ (sheafClass N.as.as)
    exact (NatIso.isIso_map_iff θ d).2 ((sheafPullback a₂ ⋙ Tori.tensorClass _).map_isIso _)
  have hd₁ : IsIso ((sheafPullback j₁).map (Φ.map d')) := by
    obtain ⟨θ⟩ := Tori.nonempty_line_comp_sheafPullback_iso w₁ (sheafClass N.as.as)
    exact (NatIso.isIso_map_iff θ d').2 ((sheafPullback a₁ ⋙ Tori.tensorClass _).map_isIso _)
  have ht {V : Prestack k} {t : Y ⟶ V} {v : V ⟶ Z} (e : t ≫ v = j) {K L : qcohHo.obj (op Z)}
      (g : K ⟶ L) (hg : IsIso ((sheafPullback v).map g)) : IsIso ((sheafPullback j).map g) := by
    subst e
    rw [sheafPullback_comp]
    exact (sheafPullback t).map_isIso _
  have hR {K L : qcohHo.obj (op Z)} (g : K ⟶ L) (hg₁ : IsIso ((sheafPullback j₁).map g))
      (hg₂ : IsIso ((sheafPullback j₂).map g)) : IsIso g := by
    obtain ⟨C, u, v, hT⟩ := Pretriangulated.distinguished_cocone_triangle g
    have key {V : Prestack k} (i : V ⟶ Z) (hi : IsIso ((sheafPullback i).map g)) :
        IsZero ((sheafPullback i).obj C) :=
      Triangle.isZero₃_of_isIso₁ _ ((sheafPullback i).map_distinguished _ hT) hi
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hz C (key j₁ hg₁) (key j₂ hg₂))
  have h₃ : IsIso ((sheafPullback j).map (a ≫ Φ.map d)) := by
    have := ht ht₁ a ha
    have := ht ht₂ _ hd₂
    rw [Functor.map_comp]
    infer_instance
  have h₄ : IsIso ((sheafPullback j).map (a' ≫ Φ.map d')) := by
    have := ht ht₂ a' ha'
    have := ht ht₁ _ hd₁
    rw [Functor.map_comp]
    infer_instance
  -- the two maps to the restriction to the intersection differ by an automorphism of `M`
  obtain ⟨b, hb⟩ := haut (asIso ((sheafPullback j).map (a' ≫ Φ.map d')) ≪≫
    (asIso ((sheafPullback j).map (a ≫ Φ.map d))).symm)
  have hb' : (sheafPullback j).map b.hom = (sheafPullback j).map (a' ≫ Φ.map d') ≫
      inv ((sheafPullback j).map (a ≫ Φ.map d)) := congrArg Iso.hom hb
  have key : (b.hom ≫ a) ≫ Φ.map d = a' ≫ Φ.map d' := by
    refine (hj.bijective_map M (m := sheafClass (Φ.obj D).as.as) ?_).1 ?_
    · rw [hΦ, ← mul_assoc, ← map_mul, hD, ← mul_assoc, hq]
    · rw [Category.assoc, Functor.map_comp, hb', Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨C, e, e', δ, ⟨i⟩, hT⟩ := exists_iso_of_locally Φ (sheafPullback j₁) (sheafPullback j₂) hR
    key (by rw [Functor.map_comp]; infer_instance) hd₁ ha' hd₂
  refine ⟨sheafClass C.as.as, ?_, ?_, (sheafClass_eq_iff.2 ⟨i⟩).trans (hΦ C)⟩
  · have : IsIso ((sheafPullback i₁).map e) :=
      (isIso_of_distinguished_square (sheafPullback i₁) hT).1 hd'
    let i' := asIso ((sheafPullback i₁).map e)
    refine (pullbackClass_sheafClass i₁ C.as.as).trans ((sheafClass_eq_iff.2 ⟨i'⟩).trans
      ((pullbackClass_sheafClass i₁ E.as.as).symm.trans ?_))
    rw [hE, map_mul, h₁.pullbackClass_eq_one, one_mul]
  · have : IsIso ((sheafPullback i₂).map e') :=
      (isIso_of_distinguished_square (sheafPullback i₂) hT).2 hd
    let i' := asIso ((sheafPullback i₂).map e')
    refine (pullbackClass_sheafClass i₂ C.as.as).trans ((sheafClass_eq_iff.2 ⟨i'⟩).trans
      ((pullbackClass_sheafClass i₂ E'.as.as).symm.trans ?_))
    rw [hE', map_mul, h₂.pullbackClass_eq_one, one_mul]

end SatakeTheory
