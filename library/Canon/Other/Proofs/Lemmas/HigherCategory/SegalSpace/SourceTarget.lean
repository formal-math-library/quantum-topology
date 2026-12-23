import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Source and target of an injectively fibrant multi-simplicial space

In an injectively fibrant multi-simplicial space the pair of source and target is a Kan
fibration at every multi-index, so its strict fibres, the spaces of morphisms, are weakly
equivalent to the homotopy fibres. A horn in `X_{1, k}` together with a filling of its two ends is a
map to `Z` out of a sub-diagram of the representable diagram at `(1, k)` times a simplex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {Z : MultiSimplicialSpace.{u} (n + 1)} {k : MultiSimplex n}

/-- The multi-simplex `(1, k)`. -/
private abbrev arrowIndex (k : MultiSimplex n) : MultiSimplex (n + 1) :=
  (MultiSimplex.cons n).obj (⦋1⦌, k)

/-- The inclusion of an end into the multi-simplex `(1, k)`. -/
private abbrev endFace (k : MultiSimplex n) (e : Fin 2) :
    (MultiSimplex.cons n).obj (⦋0⦌, k) ⟶ arrowIndex k :=
  (MultiSimplex.cons n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e, 𝟙 k)

/-- A map to `(1, k)` is constant in the first direction. -/
private def IsEnd {j : MultiSimplex (n + 1)} (f : j ⟶ arrowIndex k) : Prop :=
  ∀ a, (f 0).toOrderHom a = (f 0).toOrderHom 0

/-- The factor through an end of a map which is constant in the first direction. -/
private def endFactor {j : MultiSimplex (n + 1)} (f : j ⟶ arrowIndex k) :
    j ⟶ (MultiSimplex.cons n).obj (⦋0⦌, k) :=
  Fin.cases (motive := fun i ↦ j i ⟶ (MultiSimplex.cons n).obj (⦋0⦌, k) i)
    (SimplexCategory.const (j 0) ⦋0⦌ 0) fun i ↦ f i.succ

private lemma endFactor_endFace {j : MultiSimplex (n + 1)} {f : j ⟶ arrowIndex k}
    (h : IsEnd f) : endFactor f ≫ endFace k ((f 0).toOrderHom 0) = f := by
  funext i
  cases i using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ (h a).symm))
  | succ i => exact (Category.comp_id (f i.succ) :)

private lemma endFactor_comp {j j' : MultiSimplex (n + 1)} (a : j' ⟶ j) (f : j ⟶ arrowIndex k) :
    endFactor (a ≫ f) = a ≫ endFactor f := by
  funext i
  cases i using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
  | succ i => rfl

private lemma isEnd_comp {j j' : MultiSimplex (n + 1)} (a : j' ⟶ j) {f : j ⟶ arrowIndex k}
    (h : IsEnd f) : IsEnd (a ≫ f) ∧ ((a ≫ f) 0).toOrderHom 0 = (f 0).toOrderHom 0 := by
  refine ⟨fun b ↦ ?_, h _⟩
  exact (h ((a 0).toOrderHom b)).trans (h ((a 0).toOrderHom 0)).symm

/-- The maps to `(1, k)` which are constant in the first direction. -/
private def ends (k : MultiSimplex n) (j : MultiSimplex (n + 1)) :
    (discreteSSet (ULift.{u} (j ⟶ arrowIndex k))).Subcomplex where
  obj _ := {f | IsEnd f.down}
  map _ _ h := h

/-- Source and target of an injectively fibrant multi-simplicial space form a Kan fibration. -/
theorem fibration_source_target (hX : IsInjectivelyFibrant Z) (k : MultiSimplex n) :
    Fibration (lift (Z.sourceMap.app (op k)) (Z.targetMap.app (op k))) := by
  classical
  rw [fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨h⟩⟩ := hi
  refine ⟨fun {u b} sq ↦ ?_⟩
  let endsIndex : (MultiSimplex (n + 1))ᵒᵖ := op ((MultiSimplex.cons n).obj (⦋0⦌, k))
  let be : Fin 2 → ((Δ[m + 1] : SSet.{u}) ⟶ Z.obj endsIndex) :=
    ![b ≫ fst _ _, b ≫ snd _ _]
  have e₀ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
  have e₁ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have hs : Z.sourceMap.app (op k) = Z.map (endFace k 0).op := by
    rw [endFace, ← e₀]; rfl
  have ht : Z.targetMap.app (op k) = Z.map (endFace k 1).op := by
    rw [endFace, ← e₁]; rfl
  have hbe : ∀ e, u ≫ Z.map (endFace k e).op = Λ[m + 1, h].ι ≫ be e := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [← hs]
      exact (congrArg (u ≫ ·) (lift_fst _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) sq.w).trans
          (Category.assoc _ _ _)))
    · rw [← ht]
      exact (congrArg (u ≫ ·) (lift_snd _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) sq.w).trans
          (Category.assoc _ _ _)))
  -- the representable diagram at `(1, k)` times the simplex, and its sub-diagram
  let R : (MultiSimplex (n + 1))ᵒᵖ ⥤ SSet.{u} :=
    yoneda.obj (arrowIndex k) ⋙ uliftFunctor.{u, 0} ⋙ Functor.const SimplexCategoryᵒᵖ
  let W : (MultiSimplex (n + 1))ᵒᵖ ⥤ SSet.{u} := R ⋙ tensorRight Δ[m + 1]
  let S : ∀ j : (MultiSimplex (n + 1))ᵒᵖ, (W.obj j).Subcomplex :=
    fun j ↦ (ends k j.unop).unionProd Λ[m + 1, h]
  have hS : ∀ {j j' : (MultiSimplex (n + 1))ᵒᵖ} (a : j ⟶ j') {l : SimplexCategoryᵒᵖ}
      (z : (W.obj j).obj l), z ∈ (S j).obj l → (W.map a).app l z ∈ (S j').obj l := by
    rintro j j' a l ⟨f, s⟩ (⟨-, hz⟩ | ⟨hz, -⟩)
    · exact Or.inl ⟨trivial, hz⟩
    · exact Or.inr ⟨(isEnd_comp a.unop hz).1, trivial⟩
  let S' : (MultiSimplex (n + 1))ᵒᵖ ⥤ SSet.{u} :=
    { obj := fun j ↦ (S j).toSSet
      map := fun {j j'} a ↦ SSet.Subcomplex.lift ((S j).ι ≫ W.map a) (by
        rintro l _ ⟨⟨z, hz⟩, rfl⟩
        exact hS a z hz)
      map_id := fun j ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id j) l) z.1
      map_comp := fun a a' ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_comp a a') l) z.1 }
  let ι : S' ⟶ W := { app := fun j ↦ (S j).ι, naturality := fun _ _ _ ↦ rfl }
  let val : ∀ (j : (MultiSimplex (n + 1))ᵒᵖ) (l : SimplexCategoryᵒᵖ),
      (S'.obj j).obj l → (Z.obj j).obj l := fun j l z ↦
    if hz : IsEnd z.1.1.down then
      (Z.map (endFactor z.1.1.down).op).app l
        ((be ((z.1.1.down 0).toOrderHom 0)).app l z.1.2)
    else (Z.map (Quiver.Hom.op z.1.1.down)).app l
      (u.app l ⟨z.1.2, z.2.elim (fun x ↦ x.2) fun x ↦ absurd x.1 hz⟩)
  have val_pos : ∀ {j l} (z : (S'.obj j).obj l), IsEnd z.1.1.down → val j l z =
      (Z.map (endFactor z.1.1.down).op).app l ((be ((z.1.1.down 0).toOrderHom 0)).app l z.1.2) :=
    fun z hz ↦ dif_pos hz
  have val_neg : ∀ {j l} (z : (S'.obj j).obj l) (hz : ¬ IsEnd z.1.1.down), val j l z =
      (Z.map (Quiver.Hom.op z.1.1.down)).app l
        (u.app l ⟨z.1.2, z.2.elim (fun x ↦ x.2) fun x ↦ absurd x.1 hz⟩) :=
    fun z hz ↦ dif_neg hz
  have key : ∀ {j : (MultiSimplex (n + 1))ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (f : j.unop ⟶ arrowIndex k) (s : (Δ[m + 1] : SSet.{u}).obj l)
      (hs : s ∈ Λ[m + 1, h].obj l), IsEnd f →
      (Z.map f.op).app l (u.app l ⟨s, hs⟩) =
        (Z.map (endFactor f).op).app l ((be ((f 0).toOrderHom 0)).app l s) := by
    intro j l f s hs' hf
    refine (congrArg (fun g ↦ (Z.map (Quiver.Hom.op g)).app l (u.app l ⟨s, hs'⟩))
      (endFactor_endFace hf).symm).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Z.map_comp (endFace k ((f 0).toOrderHom 0)).op (endFactor f).op) l) _).trans ?_
    exact congrArg ((Z.map (endFactor f).op).app l) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hbe ((f 0).toOrderHom 0)) l) ⟨s, hs'⟩)
  let w : S' ⟶ Z :=
    { app := fun j ↦
        { app := fun l ↦ ↾val j l
          naturality := fun l l' g ↦ by
            ext z
            change val j l' ((S'.obj j).map g z) = (Z.obj j).map g (val j l z)
            by_cases hz : IsEnd z.1.1.down
            · refine (val_pos ((S'.obj j).map g z) hz).trans ?_
              rw [val_pos z hz]
              exact (congrArg _ (NatTrans.naturality_apply (be _) g z.1.2)).trans
                (NatTrans.naturality_apply _ g _)
            · refine (val_neg ((S'.obj j).map g z) hz).trans ?_
              rw [val_neg z hz]
              exact (congrArg ((Z.map (Quiver.Hom.op z.1.1.down)).app l')
                (NatTrans.naturality_apply u g
                (⟨z.1.2, z.2.elim (fun x ↦ x.2) fun x ↦ absurd x.1 hz⟩ :
                  (Λ[m + 1, h] : SSet.{u}).obj l))).trans (NatTrans.naturality_apply _ g _) }
      naturality := fun j j' a ↦ by
        ext l z
        change val j' l ((S'.map a).app l z) = (Z.map a).app l (val j l z)
        have comp : ∀ {c : MultiSimplex (n + 1)} (g : j.unop ⟶ c)
            (x : (Z.obj (op c)).obj l),
            (Z.map (a.unop ≫ g).op).app l x = (Z.map a).app l ((Z.map g.op).app l x) :=
          fun g x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp g.op a) l) x
        by_cases hz : IsEnd z.1.1.down
        · refine (val_pos ((S'.map a).app l z) (isEnd_comp a.unop hz).1).trans ?_
          rw [val_pos z hz]
          refine Eq.trans ?_ (comp _ _)
          rw [← endFactor_comp]
          exact congrArg (fun e ↦ (Z.map (endFactor (a.unop ≫ z.1.1.down)).op).app l
            ((be e).app l z.1.2)) (isEnd_comp a.unop hz).2
        · rw [val_neg z hz]
          refine Eq.trans ?_ (comp _ _)
          by_cases hz' : IsEnd (a.unop ≫ z.1.1.down)
          · exact (val_pos ((S'.map a).app l z) hz').trans
              (key (j := j') (a.unop ≫ z.1.1.down) z.1.2 _ hz').symm
          · exact val_neg ((S'.map a).app l z) hz' }
  have : Mono ι := by
    have : ∀ j, Mono (ι.app j) := fun j ↦ inferInstanceAs (Mono (S j).ι)
    exact NatTrans.mono_of_mono_app _
  obtain ⟨v, hv⟩ := hX ι this
    (fun j ↦ IsWeakEquivalence.of_anodyne
      (SSet.anodyneExtensions_unionProd_ι _ _ (SSet.anodyneExtensions.horn_ι h))) w
  have hv' : ∀ j l (z : (S'.obj j).obj l), (v.app j).app l z.1 = val j l z := fun j l z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv j) l) z
  refine ⟨⟨⟨lift (SSet.const (ULift.up.{u} (𝟙 (arrowIndex k)))) (𝟙 _) ≫
    v.app (op (arrowIndex k)), ?_, ?_⟩⟩⟩
  · ext l ⟨s, hs'⟩
    have := hv' (op (arrowIndex k)) l ⟨(⟨𝟙 (arrowIndex k)⟩, s), Or.inl ⟨trivial, hs'⟩⟩
    refine this.trans ?_
    have hne : ¬ IsEnd (𝟙 (arrowIndex k)) := fun h' ↦
      absurd (h' (1 : Fin 2)) (show ¬ ((1 : Fin 2) = 0) by decide)
    refine (val_neg _ hne).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id _) l) _
  · have face : ∀ e, lift (SSet.const (ULift.up.{u} (𝟙 (arrowIndex k)))) (𝟙 _) ≫
        v.app (op (arrowIndex k)) ≫ Z.map (endFace k e).op = be e := fun e ↦ by
      ext l s
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality (endFace k e).op) l)
        ((⟨𝟙 (arrowIndex k)⟩, s) : (_ × _))).symm.trans ?_
      have he : IsEnd (endFace k e ≫ 𝟙 (arrowIndex k)) := fun _ ↦ rfl
      refine (hv' _ l ⟨(⟨endFace k e ≫ 𝟙 (arrowIndex k)⟩, s), Or.inr ⟨he, trivial⟩⟩).trans ?_
      refine (val_pos _ he).trans ?_
      have : endFactor (endFace k e ≫ 𝟙 (arrowIndex k)) = 𝟙 _ := by
        funext i
        cases i using Fin.cases with
        | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦
            Subsingleton.elim (α := Fin 1) _ _))
        | succ i => exact (Category.comp_id (𝟙 (k i)) :)
      rw [this]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id _) l) _
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst]
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun q ↦ _ ≫ v.app (op (arrowIndex k)) ≫ q) hs).trans (face 0))
    · rw [Category.assoc, lift_snd]
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun q ↦ _ ≫ v.app (op (arrowIndex k)) ≫ q) ht).trans (face 1))

private lemma mem_ofSimplex_zero_iff {S : SSet.{u}} (a : S _⦋0⦌) {l : SimplexCategoryᵒᵖ}
    (σ : S.obj l) :
    σ ∈ (SSet.Subcomplex.ofSimplex a).obj l ↔ σ = (SSet.const (X := S) a).app l σ := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, rfl⟩
    exact congrArg (fun g : l.unop ⟶ ⦋0⦌ ↦ S.map g.op a) (Subsingleton.elim _ _)
  · exact fun h ↦ ⟨SimplexCategory.const _ _ 0, h.symm⟩

private lemma mem_homSubcomplex_iff (x y : Z.Object) (k : MultiSimplex n) {l : SimplexCategoryᵒᵖ}
    (σ : ((Z.slice.obj (op ⦋1⦌)).obj (op k)).obj l) :
    σ ∈ (homSubcomplex x y k).obj l ↔
      (lift (Z.sourceMap.app (op k)) (Z.targetMap.app (op k))).app l σ =
        (SSet.const (X := (Z.slice.obj (op ⦋1⦌)).obj (op k))
          (show ((Z.slice.obj (op ⦋0⦌)).obj (op k) ⊗ (Z.slice.obj (op ⦋0⦌)).obj (op k)) _⦋0⦌ from
            (objectSimplex x k, objectSimplex y k))).app l σ :=
  ⟨fun h ↦ Prod.ext ((mem_ofSimplex_zero_iff _ _).1 h.1) ((mem_ofSimplex_zero_iff _ _).1 h.2),
    fun h ↦ ⟨(mem_ofSimplex_zero_iff _ _).2 (congrArg Prod.fst h),
      (mem_ofSimplex_zero_iff _ _).2 (congrArg Prod.snd h)⟩⟩

/-- The morphisms from `x` to `y` commute with source and target over the pair `(x, y)`. -/
theorem homι_source_target (x y : Z.Object) (k : MultiSimplex n) :
    (homι x y).app (op k) ≫ lift (Z.sourceMap.app (op k)) (Z.targetMap.app (op k)) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const
        (show ((Z.slice.obj (op ⦋0⦌)).obj (op k) ⊗ (Z.slice.obj (op ⦋0⦌)).obj (op k)) _⦋0⦌ from
          (objectSimplex x k, objectSimplex y k)) := by
  refine SSet.hom_ext fun l ↦ ?_
  ext σ
  exact (mem_homSubcomplex_iff x y k σ.1).1 σ.2

/-- In an injectively fibrant multi-simplicial space the pairs of ends form a Kan complex. -/
theorem kanComplex_ends (hX : IsInjectivelyFibrant Z) (k : MultiSimplex n) :
    SSet.KanComplex
      ((Z.slice.obj (op ⦋0⦌)).obj (op k) ⊗ (Z.slice.obj (op ⦋0⦌)).obj (op k)) := by
  have : SSet.KanComplex ((Z.slice.obj (op ⦋0⦌)).obj (op k)) :=
    IsInjectivelyFibrant.kanComplex_obj hX (op ((MultiSimplex.cons n).obj (⦋0⦌, k)))
  rw [SSet.KanComplex.iff]
  intro m i f hf
  obtain ⟨a, ha⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ fst _ _)
  obtain ⟨b, hb⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ snd _ _)
  refine ⟨lift a b, fun j hj ↦ ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, comp_lift, ← ha, ← hb,
    show lift (hf.desc ≫ fst _ _) (hf.desc ≫ snd _ _) = hf.desc by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]]
  simp

/-- In an injectively fibrant multi-simplicial space the morphisms from `x` to `y` are weakly
equivalent, at every multi-index, to the homotopy fibre of source and target over `(x, y)`. -/
theorem isWeakEquivalence_hom_homotopyFiber (hX : IsInjectivelyFibrant Z) (x y : Z.Object)
    (k : MultiSimplex n) :
    haveI := kanComplex_ends hX k
    IsWeakEquivalence (homotopyFiberProduct.lift ((homι x y).app (op k))
      (SSet.stdSimplex.isTerminalObj₀.from _) (homι_source_target x y k)) := by
  have := kanComplex_ends hX k
  have := fibration_source_target hX k
  exact isWeakEquivalence_fibre_lift _ _ (homSubcomplex x y k)
    (fun _ σ ↦ mem_homSubcomplex_iff x y k σ) _

end Canon.MultiSimplicialSpace
