import Canon.Lemmas.StatementNotions.Supercohomology.EnlargedPassage
import Canon.Lemmas.StatementNotions.Supercohomology.EnlargedRestriction

/-!
# Passages and restrictions of enlarged contexts

The isomorphism between the enlargement of a restriction of a context and the restriction of its
enlargement keeps the passages.

## Main results

* `StatementNotions.KappaPassage.isMap_restrictEnlarged`: this statement.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace FurtherProofs

open Cells

section

variable {k : Type w} [Field k] {ι κ : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The second factor of a composite has trivial isomorphisms if the composite has those of the
first. -/
theorem cell_compatIso_eq_one {X Y Z : CentralCat.{w, u} k ι E} {Φ : X ⟶ Y} {Ψ : Y ⟶ Z} {Θ : X ⟶ Z}
    (h : Φ ≫ Ψ = Θ) {i : ι} {e : E} (h' : mapFun (Ψ.functor.fn i i) (cell (compatIso Φ i e).hom) =
      cell (compatIso Θ i e).hom) : cell (compatIso Ψ i e).hom = 1 := by
  subst h
  rw [cell_compatIso_comp] at h'
  exact (((CoherentSections.isUnit_cell _).map _).mul_left_cancel ((mul_one _).trans h')).symm

open GrayCategories (Summand)
open MultifusionClassification (summands summandsInclusion)

theorem cell_compatIso_comp_inclusion {X Y : CentralCat.{w, u} k ι E} (Φ : X ⟶ Y) (i : ι) (e : E) :
    cell (compatIso (Φ ≫ summandsInclusion.app Y) i e).hom =
      mapFun ((Summand.inclusion.app Y.toGrayCat).fn i i) (cell (compatIso Φ i e).hom) :=
  (cell_compatIso_comp Φ (summandsInclusion.app Y) i e).trans
    ((congrArg (_ * ·) (StatementNotions.cell_compatIso_summands i e)).trans (mul_one _))

variable (c : κ → ι)

theorem mapFun_reindex_whole {D : LinearGrayCat.{w, u} k ι} {D' : LinearGrayCat.{w, u} k κ}
    (Φ : D' ⟶ D.reindex c) {i j : κ} {x y : D'.hom i j} {f g : x ⟶ y} (η : f ⟶ g) :
    mapFun ((Summand.functor.map Φ ≫ (Summand.reindex k c).hom.app D).fn i j)
        (mapFun ((Summand.inclusion.app D').fn i j) (cell η)) =
      mapFun ((Summand.inclusion.app D).fn (c i) (c j)) (mapFun (Φ.fn i j) (cell η)) :=
  congrArg (fun Ψ : D' ⟶ Summand.functor.obj (D.reindex c) =>
    cell (((Ψ.fn i j).map x y).map η)) (Summand.inclusion.naturality Φ).symm

variable {c} {X' T' : CentralCat.{w, u} k κ E} {Y T : CentralCat.{w, u} k ι E}
  {R : X'.toGrayCat ⟶ Y.toGrayCat.reindex c} {Θ : summands.obj X' ⟶ (summands.obj Y).reindex c}
  (hΘ : Θ.functor = Summand.functor.map R ≫ (Summand.reindex k c).hom.app Y.toGrayCat)
  {η' : T.reindex c ⟶ X'} {η : T ⟶ Y}

include hΘ in
theorem cell_compatIso_restriction (h : (η' ≫ summandsInclusion.app X') ≫ Θ =
      CentralCat.reindexHom c (η ≫ summandsInclusion.app Y)) {i : κ} {e : E}
    (h' : mapFun (R.fn i i) (cell (compatIso η' i e).hom) = cell (compatIso η (c i) e).hom) :
    cell (compatIso Θ i e).hom = 1 := by
  refine cell_compatIso_eq_one h ?_
  refine (congrArg _ (cell_compatIso_comp_inclusion η' i e)).trans (Eq.trans ?_
    (cell_compatIso_comp_inclusion η (c i) e).symm)
  rw [hΘ, ← h']
  exact mapFun_reindex_whole c R (compatIso η' i e).hom

end

end FurtherProofs

namespace FurtherProofs.RelativeProduct

open Cells

variable {k : Type w} [Field k] [IsAlgClosed k] {ι κ : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  (c : κ → ι) {X D : CentralCat.{w, u} k ι E} {i j : κ}
  {P Q : (relativeProduct (X.reindex c) (D.reindex c)).hom i j} {p q : P ⟶ Q}
  {w : Cells ((relativeProduct (X.reindex c) (D.reindex c)).hom i j)}
  {x : Cells ((X.reindex c).toGrayCat.hom i j)} {y : Cells ((D.reindex c).toGrayCat.hom i j)}

/-- The restriction of a relative tensor product has the same pairs of 2-morphisms. -/
theorem IsPairWord.ofReindex (h : IsPairWord p q w x y) :
    IsPairWord (X := X) (D := D) (i := c i) (j := c j)
      ((((RelativeProduct.ofReindex c X D).fn i j).map P Q).obj p)
      ((((RelativeProduct.ofReindex c X D).fn i j).map P Q).obj q)
      (mapFun ((RelativeProduct.ofReindex c X D).fn i j) w) x y := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨_, mapFun_cell _ _, (hu.map (EquivariantFun.ofReindex c X i j)
    (EquivariantFun.ofReindex c D i j)).congr (mapFun_id _) (mapFun_id _)⟩

/-- The exchange of the values of an object of `E` restricts to the same exchange. -/
theorem mapFun_balance (i : κ) (e : E) :
    mapFun ((RelativeProduct.ofReindex c X D).fn i i)
        (cell (balance (X.reindex c) (D.reindex c) i e)) = cell (balance X D (c i) e) := by
  obtain ⟨u, hu, h⟩ := word_balance (X.reindex c) (D.reindex c) i e
  have h' := h.map (EquivariantFun.ofReindex c X i i) (EquivariantFun.ofReindex c D i i)
  rw [hu]
  refine IsTensorWord.eq (X := X) (D := D) (i := c i) (j := c i) ⟨_, mapFun_cell _ _, h'⟩
    (word_balance X D (c i) e) ?_ ?_
  · rw [EquivariantFun.cell_ofReindex_iso, map_one, map_one, one_mul]
  · have h₁ : cell ((EquivariantFun.ofReindex c D i i).iso (D.toGrayCat.unit (c i)) e).inv = 1 :=
      EquivariantFun.cell_id_iso_inv D _ e
    rw [map_one, mul_one]
    exact (congrArg _ h₁).trans (map_one _)

end FurtherProofs.RelativeProduct

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.GrayCategories (Summand)
open FurtherProofs.MultifusionClassification (restricted summands)
open UniversalMonoid (word)

section

variable {ι κ : Type} {E : Type v} [Category.{u} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {c : κ → ι} {X : CentralCat.{0, u} ℂ κ E}
  {Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E} {w : ℂ} {P : KappaPassage X F w}
  {Q : KappaPassage Y F w} {R : X.toGrayCat ⟶ Y.toGrayCat.reindex c}
  {Θ : summands.obj X ⟶ (summands.obj Y).reindex c}

theorem isMap_restriction
    (hΘ : Θ.functor = Summand.functor.map R ≫ (Summand.reindex ℂ c).hom.app Y.toGrayCat)
    (h : ∀ i e, cell (compatIso Θ i e).hom = 1) (hk : ∀ i, R.obj i i (P.kappa i) = Q.kappa (c i))
    (hd : ∀ {i j} (x : X.toGrayCat.hom i j), Q.degree (R.obj i j x) = P.degree x)
    (hp : ∀ {i j} {x y : X.toGrayCat.hom i j} (f : x ⟶ y),
      cell (Q.pass (((R.fn i j).map x y).obj f)) = mapFun (R.fn i j) (cell (P.pass f))) :
    P.summands.IsMap 0 (Q.summands.reindex c) Θ := by
  let K := Q.summandInvolutions.reindex c
  have hk' (i : κ) : Θ.functor.obj i i (P.summandInvolutions.kappa i) = K.kappa i := by
    rw [hΘ]
    exact (Summand.image_whole _ _).trans (congrArg Summand.whole (hk i))
  have hd' {i j : κ} (x : (summands.obj X).toGrayCat.hom i j) :
      Q.summands.degree (Θ.functor.obj i j x) = P.summands.degree x := by
    rw [hΘ]
    exact hd (underObj x)
  refine ⟨hk', fun x => ?_, fun {i j x y} f => ?_⟩
  · rw [Pi.zero_apply, Pi.zero_apply, add_zero, add_zero]
    exact hd' x
  · rw [Pi.zero_apply, mul_zero, EmergentFermions.sign_zero, one_smul, KappaPassage.cell_lineMap, h,
      map_one, map_one, mul_one]
    have hl (z : (summands.obj X).toGrayCat.hom i j) (s : ZMod 2) :
        ((Θ.functor.fn i j).map z z).obj (lineAt (summands.obj X) F z s) =
          lineAt ((summands.obj Y).reindex c) F (Θ.functor.obj i j z) s := by
      have h₀ := KappaPassage.cell_lineMap (F := F) Θ z s
      rw [h, map_one] at h₀
      exact ends_eq_of_cell (h₀.trans (cell_id (𝟙 (Θ.functor.obj i j z))).symm)
    have h₁ : IsPart (B := Y.toGrayCat.hom (c i) (c j))
        (((Θ.functor.fn i j).map _ _).obj (P.summandInvolutions.after f))
        (((Θ.functor.fn i j).map _ _).obj (P.summandInvolutions.before f ≫
          lineAt (summands.obj X) F _ (P.degree (underObj x) + P.degree (underObj y))))
        (mapFun (Θ.functor.fn i j) (cell (P.passSummand f)))
        (mapFun (R.fn i j) (cell (P.pass (underArrow f)))) := by
      rw [hΘ]
      exact (P.isPart_passSummand f).image (R.fn i j)
    refine (Q.isPart_passSummand (((Θ.functor.fn i j).map x y).obj f)).eq (h₁.rename
      (Involutions.obj_tensor_kappa (K' := K) hk' x) (Involutions.obj_tensor_kappa (K' := K) hk' y)
      (Involutions.word_map_after (K' := K) hk' f) ?_) ?_
    · exact (congrArg word ((Θ.functor.fn i j).map_comp _ _)).trans (word_comp_congr
        (Involutions.word_map_before (K' := K) hk' f) ((congrArg word (hl _ _)).trans
          (word_lineAt_congr F (Y := (summands.obj Y).reindex c)
            (Involutions.obj_tensor_kappa (K' := K) hk' y)
            (congrArg₂ (· + ·) (hd' x) (hd' y)).symm)))
    · rw [hΘ]
      exact hp (underArrow f)

end

section

variable {ι κ : Type} {E : Type v} [Category.{0} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] [IsMultifusion ℂ E] {E' : Type u} [Category.{0} E']
  [Preadditive E'] [Linear ℂ E'] [MonoidalCategory E'] [BraidedCategory E'] (c : κ → ι)
  (X : CentralCat.{0, 0} ℂ ι E) (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear ℂ]
  {V : CentralCat.{0, 0} ℂ ι E'} {F : FermionLines E'} {w : ℂ} (P : KappaPassage V F w)

variable (V) in
/-- The restriction of a relative tensor product over a second braided category. -/
def restrictOver : (productOver (X.reindex c) t (V.reindex c)).toGrayCat ⟶
    (productOver X t V).toGrayCat.reindex c := ofReindex c X (restricted t V)

theorem cell_pass_restrictOver {i j : κ}
    {x y : (productOver (X.reindex c) t (V.reindex c)).toGrayCat.hom i j} (f : x ⟶ y) :
    cell ((P.product (X := X) (t := t)).pass ((((restrictOver c X t V).fn i j).map x y).obj f)) =
      mapFun ((restrictOver c X t V).fn i j)
        (cell (((P.reindex c).product (X := X.reindex c) (t := t)).pass f)) := by
  let K := (P.toInvolutions.product (X := X) (t := t)).reindex c
  have hk (i : κ) : (restrictOver c X t V).obj i i
      (((P.reindex c).product (X := X.reindex c) (t := t)).kappa i) = K.kappa i := rfl
  refine (P.word_passPair ((((restrictOver c X t V).fn i j).map x y).obj f)).eq
    (KappaPassage.pairWord_rename (((P.reindex c).word_passPair (X := X.reindex c) (t := t)
      f).ofReindex (X := X) (D := restricted t V) c)
      (Involutions.obj_tensor_kappa (K' := K) hk x) (Involutions.obj_tensor_kappa (K' := K) hk y)
      (Involutions.word_map_after (K' := K) hk f) ?_) rfl rfl
  exact (congrArg word (((restrictOver c X t V).fn i j).map_comp _ _)).trans (word_comp_congr
    (Involutions.word_map_before (K' := K) hk f)
    (congrArg word (Functor.congr_obj ((restrictOver c X t V).actLeft_comp_fn _) _)))

end

namespace KappaPassage

open FurtherProofs.MultifusionClassification (overLeg restrictEnlarged
  toEnlarged_restrictEnlarged)

variable {ι κ ω : Type} [Subsingleton ω] (b : ι → ω) (c : κ → ι)
  {V : CentralCat.{0, 0} ℂ ω (SuperVec ℂ).1} (hV : IsCompletedDelooping V)
  (T : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1) {F : FermionLines (SuperVec ℂ).1} {w : ℂ}
  (P : KappaPassage V F w)

theorem cell_compatIso_restrictEnlarged (i : κ) (e : (SuperVec ℂ).1) :
    cell (compatIso (restrictEnlarged b c hV T).hom i e).hom = 1 :=
  cell_compatIso_restriction (R := restrictOver c T (𝟭 _) (V.reindex b)) (η := overLeg b T V)
    (η' := overLeg (b ∘ c) (T.reindex c) V) rfl (toEnlarged_restrictEnlarged b c hV T)
    (mapFun_balance c i e)

/-- The restriction of enlarged contexts keeps the passages. -/
theorem isMap_restrictEnlarged :
    ((P.reindex (b ∘ c)).enlarge (T.reindex c)).IsMap 0 (((P.reindex b).enlarge T).reindex c)
      (restrictEnlarged b c hV T).hom :=
  isMap_restriction (R := restrictOver c T (𝟭 _) (V.reindex b)) rfl
    (cell_compatIso_restrictEnlarged b c hV T) (fun _ => rfl) (fun _ => rfl)
      (cell_pass_restrictOver c T (𝟭 _) (P.reindex b))

end KappaPassage

end StatementNotions
