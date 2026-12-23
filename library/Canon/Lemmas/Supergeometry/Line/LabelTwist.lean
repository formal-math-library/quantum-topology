import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Lemmas.Supergeometry.Line.LabelMaps

/-!
# The twist of a set of labels

For a finite set `F` of labels there is a twist that gives a bordism the functions on the labellings
of the components of its core by elements of `F`.

## Main definitions

* `Supermanifold.labelTwist F I X`: the twist.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace Supermanifold

open ModuleSheaf LineBordism FiniteCovering

variable {S : Supermanifold.{0}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
  {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
  {g₂ : Germ B₂.core B.core} (F : Type) [Finite F]

/-- The product of functions on the labellings of two bordisms that are glued. -/
def LineBordism.IsGluing.mulLabels (g : IsGluing g₁ g₂) :
    Bilinear ((B₂.labels F).sheaf (functionsSheaf S)) ((B₁.labels F).sheaf (functionsSheaf S))
      ((B.labels F).sheaf (functionsSheaf S)) :=
  mul g.onSecond g.onFirst

theorem LineBordism.IsGluing.isTensorOver_mulLabels (g : IsGluing g₁ g₂) :
    (g.mulLabels F).IsTensorOver ((isGluing_reflLeft B₂).mulLabels F)
      ((isGluing_reflRight B₁).mulLabels F) := by
  have hd := bijective_onCore g.2.2 g.proj_first g.proj_second
  have e := Germ.toFun_comm g.2.1.2.2
  refine isTensorOver_mul (fun _ _ => rfl) (fun _ _ => rfl) (fun s l l' h => ?_) (fun s l => ?_)
    fun s l₂ l₁ h => ?_
  · refine Subtype.ext (funext ((hd s).2.forall.2 ?_))
    rintro (y | y)
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) y.1
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) y
  · exact Subtype.ext (funext fun y => congrArg l.1 (Subtype.ext
      (e ⟨y.1.1, (core_refl Y₁).subset y.1.2⟩).symm))
  · obtain ⟨l, hl₂, hl₁⟩ := exists_glued_label (continuous_onCore _ _ s) (continuous_onCore _ _ s)
      (hd s) l₁.2 l₂.2 fun b hb => by
        obtain ⟨y, hy⟩ := not_not.1 hb
        let a : Y₁.refl.CoreAt s := ⟨⟨y.1, (core_refl Y₁).superset y.2⟩,
          (B₁.proj_outgoing y).symm.trans
            ((congrArg (fun x : B₁.core => B₁.family.proj x) hy).trans b.2)⟩
        exact ⟨⟨B₂.incoming.toFun y, (B₂.proj_incoming y).trans a.2⟩,
          Subtype.ext ((e y).symm.trans (congrArg _ hy)),
          (congrFun (congrArg Subtype.val h) a).trans (congrArg l₁.1 (Subtype.ext hy))⟩
    exact ⟨l, Subtype.ext hl₂, Subtype.ext hl₁⟩

section Union

variable {Y₀' Y₁' Z₀ Z₁ : LineObject S} {B : LineBordism Y₀ Y₁} {B' : LineBordism Y₀' Y₁'}
  {C : LineBordism Z₀ Z₁} {φ : LineBordism.Map (.id S) B C} {φ' : LineBordism.Map (.id S) B' C}

/-- The product of functions on the labellings of two bordisms and their disjoint union. -/
def LineBordism.Map.mulLabels (φ : LineBordism.Map (.id S) B C)
    (φ' : LineBordism.Map (.id S) B' C) :
    Bilinear ((B.labels F).sheaf (functionsSheaf S)) ((B'.labels F).sheaf (functionsSheaf S))
      ((C.labels F).sheaf (functionsSheaf S)) :=
  mul φ.onLabels φ'.onLabels

theorem LineBordism.Map.IsUnion.isTensor_mulLabels (w : φ.IsUnion φ') :
    (φ.mulLabels F φ').IsTensor := by
  have hw : Function.Bijective (Sum.elim (fun x : (univ : Set B.core) => φ.onFamily.toFun x)
      φ'.onFamily.toFun) := (congrArg Function.Bijective (funext (Sum.rec (fun _ => rfl)
        fun _ => rfl))).mp (w.2.2.comp ((Equiv.Set.univ B.core).sumCongr (.refl _)).bijective)
  have hd := bijective_onCore hw φ.proj_toFun φ'.proj_toFun
  refine isTensor_mul fun s => ⟨fun l l' h => Subtype.ext (funext ((hd s).2.forall.2 ?_)),
    fun l => ?_⟩
  · rintro (y | y)
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) y.1
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) y
  · obtain ⟨l, hl₂, hl₁⟩ := exists_glued_label (continuous_onCore _ _ s) (continuous_onCore _ _ s)
      (hd s) l.1.2 l.2.2 fun b hb => (hb trivial).elim
    exact ⟨l, Prod.ext (Subtype.ext hl₁) (Subtype.ext hl₂)⟩

end Union

section Push

variable {Y₀' Y₁' Y₀'' Y₁'' Z₀ Z₁ : LineObject S} {B : LineBordism Y₀ Y₁} {B' : LineBordism Y₀' Y₁'}
  {B'' : LineBordism Y₀'' Y₁''} {C : LineBordism Z₀ Z₁} {F}

theorem LineBordism.Map.push_push {ψ : LineBordism.Map (.id S) B' B}
    {φ : LineBordism.Map (.id S) B'' B'} {χ : LineBordism.Map (.id S) B'' B} (h : ψ.comp φ = χ)
    {U : Opens S.space} (σ : (B.labels F).Section U) :
    φ.onLabels.push (ψ.onLabels.push σ) = χ.onLabels.push σ :=
  section_ext fun s _ => congrArg (σ.1 s).1
    (Subtype.ext (Germ.toFun_toFun (congrArg Map.onFamily h) _))

theorem LineBordism.Map.push_comm {ψ : LineBordism.Map (.id S) B' B}
    {φ : LineBordism.Map (.id S) B'' B'} {ψ' : LineBordism.Map (.id S) C B}
    {φ' : LineBordism.Map (.id S) B'' C} (h : ψ.comp φ = ψ'.comp φ') {U : Opens S.space}
    (σ : (B.labels F).Section U) :
    φ.onLabels.push (ψ.onLabels.push σ) = φ'.onLabels.push (ψ'.onLabels.push σ) :=
  section_ext fun s _ => congrArg (σ.1 s).1
    (Subtype.ext (Germ.toFun_comm (congrArg Map.onFamily h) _))

end Push

section Map

variable {T : Supermanifold.{0}} {f : Hom T S} {Y₀' Y₁' : LineObject T} {B' : LineBordism Y₀' Y₁'}
  {B : LineBordism Y₀ Y₁}

/-- The pullback of functions on the labellings along a fibrewise invertible map. -/
def LineBordism.Map.pullLabels (φ : LineBordism.Map f B' B) (h : φ.IsFibrewise) :
    Cohomomorphism f ((B.labels F).sheaf (functionsSheaf S))
      ((B'.labels F).sheaf (functionsSheaf T)) :=
  φ.onLabels.pullback h.bijective_onLabels

variable {F}

theorem LineBordism.Map.value_pullLabels (φ : LineBordism.Map f B' B) (h : φ.IsFibrewise)
    {U V : Opens S.space} {W : Opens T.space} (hV : V ≤ U) (σ : (B.labels F).Section V)
    (hW : W ≤ Opens.comap f.toContinuousMap V)
    (x : ((B.labels F).sheaf (functionsSheaf S)).sections U) (hU : W ≤ Opens.comap _ U) :
    value hU (φ.onLabels.onSection hW σ) ((φ.pullLabels F h).app U x) =
      (functionsSheaf T).restrict hW ((pullbackMap f).app V (value hV σ x)) :=
  FiniteCovering.Map.value_pullback h.bijective_onLabels x hV σ hW hU

theorem LineBordism.Map.ext_pullLabels (φ : LineBordism.Map f B' B) (h : φ.IsFibrewise)
    {U : Opens S.space}
    {x y : ((B'.labels F).sheaf (functionsSheaf T)).sections (Opens.comap f.toContinuousMap U)}
    (hxy : ∀ (V : Opens S.space) (_ : V ≤ U) (σ : (B.labels F).Section V) (W : Opens T.space)
      (h : W ≤ Opens.comap f.toContinuousMap V) (hW : W ≤ Opens.comap f.toContinuousMap U),
        value hW (φ.onLabels.onSection h σ) x = value hW (φ.onLabels.onSection h σ) y) : x = y :=
  FiniteCovering.Map.ext_onSection (fun t => (h.bijective_onLabels t).2) le_rfl hxy

end Map

theorem ModuleSheaf.HasDegree.value {M : FiniteCovering S} {U V : Opens S.space} (hV : V ≤ U)
    (σ : M.Section V) {x : (M.sheaf (functionsSheaf S)).sections U} {p : ℕ}
    (hx : (M.sheaf (functionsSheaf S)).HasDegree x p) :
    (functionsSheaf S).HasDegree (value hV σ x) p :=
  (congrArg (FiniteCovering.value hV σ) hx).trans (map_zsmul _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The twist of a finite set of labels. -/
def labelTwist (I : ModelWithCorners ℝ E H) [I.Boundaryless] (X : Type) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X] :
    LineTwist I X where
  obj {S} _ _ B := (B.toLineBordism.labels F).sheaf (functionsSheaf S)
  map φ := φ.toMap.pullLabels F φ.isFibrewise
  isPullback_map _ := FiniteCovering.Map.isPullback_pullback _
  map_id {S _ _ B} φ h U x := φ.ext_pullLabels φ.isFibrewise fun V hV σ W hW hU => by
    refine (φ.value_pullLabels φ.isFibrewise hV σ hW x hU).trans ?_
    refine (restrict_value hV hW σ x).trans (congrArg (value hU · x) (section_ext fun s y => ?_))
    rw [h]
    rfl
  map_comp φ ψ χ h U x := χ.ext_pullLabels χ.isFibrewise fun V hV σ W hW hU => by
    have hσ : χ.onLabels.onSection hW σ =
        ψ.onLabels.onSection hW (φ.onLabels.onSection le_rfl σ) := section_ext fun s x =>
      congrArg (σ.1 _).1 (Subtype.ext (Germ.toFun_toFun
        (congrArg Map.onFamily h).symm _).symm)
    refine (χ.value_pullLabels χ.isFibrewise hV σ hW x hU).trans (Eq.symm ?_)
    rw [hσ]
    refine (ψ.value_pullLabels ψ.isFibrewise (OrderHomClass.mono _ hV) _ hW _ hU).trans ?_
    rw [φ.value_pullLabels φ.isFibrewise hV, (functionsSheaf _).restrict_refl]
    rfl
  map_flip {S _ _ B} φ h U x := φ.ext_pullLabels φ.isFibrewise fun V hV σ W hW hU => by
    refine (φ.value_pullLabels φ.isFibrewise hV σ hW x hU).trans (Eq.symm ?_)
    refine (congrArg ((functionsSheaf S).parity W) (Eq.trans ?_ (restrict_value hV hW σ x).symm)
      ).trans ((functionsSheaf S).restrict_parity hW _).symm
    refine congrArg (value hU · x) (section_ext fun s y => ?_)
    rw [h]
    rfl
  glue g := g.isGluing.mulLabels F
  isTensorOver_glue g r l hr hl := by
    obtain rfl := LineBordism.Over.Gluing.eq_reflLeft hr
    obtain rfl := LineBordism.Over.Gluing.eq_reflRight hl
    exact g.isGluing.isTensorOver_mulLabels F
  glue_assoc {S} _ _ _ _ _ _ _ _ _ _ g₁₂ g g₂₃ g' h h' h'' U x y z := ext_value fun V hV σ => by
    have e : g₁₂.isGluing.onFirst.push (g.isGluing.onFirst.push σ) = g'.isGluing.onFirst.push σ :=
      section_ext fun s x => congrArg (σ.1 s).1 (Subtype.ext (Germ.toFun_toFun h _))
    have e' : g₁₂.isGluing.onSecond.push (g.isGluing.onFirst.push σ) =
        g₂₃.isGluing.onFirst.push (g'.isGluing.onSecond.push σ) :=
      section_ext fun s x => congrArg (σ.1 s).1 (Subtype.ext (Germ.toFun_comm h' _))
    have e'' : g.isGluing.onSecond.push σ =
        g₂₃.isGluing.onSecond.push (g'.isGluing.onSecond.push σ) :=
      section_ext fun s x => congrArg (σ.1 s).1
        (Subtype.ext (Germ.toFun_toFun h''.symm _).symm)
    exact (congrArg₂ (mulBilinear S |>.app V · ·) (congrArg (fun σ => value hV σ z) e'')
      (congrArg₂ (mulBilinear S |>.app V · ·) (congrArg (fun σ => value hV σ y) e')
        (congrArg (fun σ => value hV σ x) e))).trans (mul_assoc (G := S.functions V) _ _ _).symm
  map_glue {S' S f} _ _ _ _ _ _ _ _ _ _ _ _ g' g φ₁ φ₂ φ h h' U x y :=
    φ.ext_pullLabels φ.isFibrewise fun V hV σ W hW hU => by
      have e : g'.isGluing.onFirst.push (φ.onLabels.onSection hW σ) =
          φ₁.onLabels.onSection hW (g.isGluing.onFirst.push σ) :=
        section_ext fun s x => congrArg (σ.1 _).1 (Subtype.ext (Germ.toFun_comm h _))
      have e' : g'.isGluing.onSecond.push (φ.onLabels.onSection hW σ) =
          φ₂.onLabels.onSection hW (g.isGluing.onSecond.push σ) :=
        section_ext fun s x => congrArg (σ.1 _).1 (Subtype.ext (Germ.toFun_comm h' _))
      refine (φ.value_pullLabels φ.isFibrewise hV σ hW _ hU).trans (Eq.symm ?_)
      exact (congrArg₂ (mulBilinear S' |>.app W · ·)
        ((congrArg (fun σ => value hU σ _) e').trans
          (φ₂.value_pullLabels φ₂.isFibrewise hV _ hW x hU))
        ((congrArg (fun σ => value hU σ _) e).trans
          (φ₁.value_pullLabels φ₁.isFibrewise hV _ hW y hU))).trans
            (map_mul ((S'.restrict hW).toAlgHom.comp (f.pullback V).toAlgHom) _ _).symm
  one A := (A.1.refl.labels F).unit
  map_one {S' S f} A' A φ := φ.ext_pullLabels φ.isFibrewise fun V hV σ W hW hU =>
    (φ.value_pullLabels φ.isFibrewise hV σ hW _ hU).trans
      (map_one ((S'.restrict hW).toAlgHom.comp (f.pullback V).toAlgHom))
  one_glue {S} _ _ B g h U x := by
    obtain rfl := LineBordism.Over.Gluing.eq_reflRight h
    exact ext_value fun V _ σ => one_mul (M := S.functions V) _
  glue_one {S} _ _ B g h U x := by
    obtain rfl := LineBordism.Over.Gluing.eq_reflLeft h
    exact ext_value fun V _ σ => mul_one (M := S.functions V) _
  union w := w.left.mulLabels F w.right
  isTensor_union w := w.isUnion.isTensor_mulLabels F
  union_comm {S} _ _ _ _ _ _ _ _ _ w w' h h' U x y p q hx hy := ext_value fun V hV σ => by
    have e : w.left.onLabels.push σ = w'.right.onLabels.push σ :=
      congrArg (fun φ => φ.onLabels.push σ) h
    have e' : w.right.onLabels.push σ = w'.left.onLabels.push σ :=
      congrArg (fun φ => φ.onLabels.push σ) h'
    refine ((congrArg₂ (mulBilinear S |>.app V · ·) (congrArg (fun σ => value hV σ x) e)
      (congrArg (fun σ => value hV σ y) e')).trans ?_).trans (map_zsmul (value hV σ) _ _).symm
    exact (S.functions V).mul_comm_of_parity (hx.value hV _) (hy.value hV _)
  union_assoc {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w₁₂ w w₂₃ w' h h' h'' U x y z :=
    ext_value fun V hV σ => by
      have e : w₁₂.left.onLabels.push (w.left.onLabels.push σ) = w'.left.onLabels.push σ :=
        LineBordism.Map.push_push h σ
      have e' : w₁₂.right.onLabels.push (w.left.onLabels.push σ) =
          w₂₃.left.onLabels.push (w'.right.onLabels.push σ) :=
        LineBordism.Map.push_comm h' σ
      have e'' : w.right.onLabels.push σ = w₂₃.right.onLabels.push (w'.right.onLabels.push σ) :=
        (LineBordism.Map.push_push h''.symm σ).symm
      exact (congrArg₂ (mulBilinear S |>.app V · ·)
        (congrArg₂ (mulBilinear S |>.app V · ·) (congrArg (fun σ => value hV σ x) e)
          (congrArg (fun σ => value hV σ y) e')) (congrArg (fun σ => value hV σ z) e'')).trans
            (mul_assoc (G := S.functions V) _ _ _)
  map_union {S' S f} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w' w φ₁ φ₂ φ h h' U x y :=
    φ.ext_pullLabels φ.isFibrewise fun V hV σ W hW hU => by
      have e : w'.left.onLabels.push (φ.onLabels.onSection hW σ) =
          φ₁.onLabels.onSection hW (w.left.onLabels.push σ) :=
        section_ext fun s x => congrArg (σ.1 _).1
          (Subtype.ext (Germ.toFun_comm (congrArg Map.onFamily h) _))
      have e' : w'.right.onLabels.push (φ.onLabels.onSection hW σ) =
          φ₂.onLabels.onSection hW (w.right.onLabels.push σ) :=
        section_ext fun s x => congrArg (σ.1 _).1
          (Subtype.ext (Germ.toFun_comm (congrArg Map.onFamily h') _))
      refine (φ.value_pullLabels φ.isFibrewise hV σ hW _ hU).trans (Eq.symm ?_)
      exact (congrArg₂ (mulBilinear S' |>.app W · ·)
        ((congrArg (fun σ => value hU σ _) e).trans
          (φ₁.value_pullLabels φ₁.isFibrewise hV _ hW x hU))
        ((congrArg (fun σ => value hU σ _) e').trans
          (φ₂.value_pullLabels φ₂.isFibrewise hV _ hW y hU))).trans
            (map_mul ((S'.restrict hW).toAlgHom.comp (f.pullback V).toAlgHom) _ _).symm
  glue_union {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g g' k w₁ w₂ w h₁ h₂ h₃ h₄ U
      x₁ x₁' x₂ x₂' p q hp hq := ext_value fun V hV σ => by
    have e₁ : w₁.left.onLabels.push (k.isGluing.onFirst.push σ) =
        g.isGluing.onFirst.push (w.left.onLabels.push σ) :=
      section_ext fun s x => congrArg (σ.1 s).1
        (Subtype.ext (Germ.toFun_comm h₁ _).symm)
    have e₂ : w₁.right.onLabels.push (k.isGluing.onFirst.push σ) =
        g'.isGluing.onFirst.push (w.right.onLabels.push σ) :=
      section_ext fun s x => congrArg (σ.1 s).1
        (Subtype.ext (Germ.toFun_comm h₃ _).symm)
    have e₃ : w₂.left.onLabels.push (k.isGluing.onSecond.push σ) =
        g.isGluing.onSecond.push (w.left.onLabels.push σ) :=
      section_ext fun s x => congrArg (σ.1 s).1
        (Subtype.ext (Germ.toFun_comm h₂ _).symm)
    have e₄ : w₂.right.onLabels.push (k.isGluing.onSecond.push σ) =
        g'.isGluing.onSecond.push (w.right.onLabels.push σ) :=
      section_ext fun s x => congrArg (σ.1 s).1
        (Subtype.ext (Germ.toFun_comm h₄ _).symm)
    refine ((congrArg₂ (mulBilinear S |>.app V · ·)
      (congrArg₂ (mulBilinear S |>.app V · ·) (congrArg (fun σ => value hV σ x₂) e₃)
        (congrArg (fun σ => value hV σ x₂') e₄))
      (congrArg₂ (mulBilinear S |>.app V · ·) (congrArg (fun σ => value hV σ x₁) e₁)
        (congrArg (fun σ => value hV σ x₁') e₂))).trans ?_).trans (map_zsmul (value hV σ) _ _).symm
    exact (S.functions V).mul_mul_mul_comm_of_parity (hp.value hV _)
      (hq.value hV _)
  isFreeOn_one A hA := by
    have : IsEmpty (LineBordism.Over.refl A).toLineBordism.core := ⟨fun x =>
      isEmptyElim ((core_refl A.1).subset x.2).choose⟩
    exact isFreeOn_unit (fun s => ⟨fun l l' => Subtype.ext (funext fun x => isEmptyElim x.1)⟩)
      ⟨fun s => ⟨fun x => isEmptyElim x.1, .of_constant _ fun x => isEmptyElim x.1⟩,
        .of_constant _ fun x => isEmptyElim x.1⟩
  one_union {S} _ _ _ _ _ _ _ w φ h e U x := φ.ext_pullLabels φ.isFibrewise
    fun V hV σ W hW hU => by
      refine (φ.value_pullLabels φ.isFibrewise hV σ hW _ hU).trans ?_
      refine (congrArg ((functionsSheaf S).restrict hW) (one_mul (M := S.functions V) _)).trans ?_
      refine (restrict_value hV hW (w.right.onLabels.push σ) x).trans ?_
      rw [← e]
      rfl

end Supermanifold

end
