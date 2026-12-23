import Canon.Lemmas.Supergeometry.Line.ClosedValue
import Canon.Lemmas.Supergeometry.Line.EmptyLocus
import Canon.Lemmas.Supergeometry.Summand

/-!
# Field theories that vanish on nonempty objects

Every field theory can be replaced by zero on all objects and bordisms with nonempty core.

## Main definitions

* `Supermanifold.LineFieldTheory.onEmpty Φ`: the field theory that agrees with `Φ` where the cores
  are empty and is zero elsewhere.

## Main results

* `Supermanifold.LineFieldTheory.isClosedValue_onEmpty`: its value at circles is zero.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]
  {g : C^∞⟮I, X; K, Z⟯} {T : LineTwist K Z} {S : Supermanifold.{u}}

theorem indicator_smul_of_le {V : ModuleSheaf S} {K L : Clopens S.space} (h : K ≤ L)
    {U : Opens S.space} (x : V.sections U) :
    indicator K U • indicator L U • x = indicator K U • x := by
  rw [smul_smul, indicator_mul, inf_eq_left.2 h]

theorem ModuleSheaf.IsFreeOn.cut {V : ModuleSheaf S} {v : V.sections ⊤} (hv : V.IsFreeOn v)
    {K : Clopens S.space} (hK : K = ⊤) {h : v ∈ V.cutSections K ⊤} : (V.cut K).IsFreeOn ⟨v, h⟩ := by
  intro U
  let := functionsTopology S U
  have e : Function.Surjective (Subtype.val : V.cutSections K U → V.sections U) := fun x => ⟨⟨x, by
    change indicator K U • x = x
    rw [hK, indicator_of_le le_top, one_smul]⟩, rfl⟩
  let φ := Topology.IsEmbedding.subtypeVal.toHomeomorphOfSurjective e
  have e' : (fun a : S.functions U => a • (V.cut K).restrict (le_top : U ≤ ⊤) ⟨v, h⟩) =
      φ.symm ∘ fun a : S.functions U => a • V.restrict (le_top : U ≤ ⊤) v :=
    funext fun a => (φ.symm_apply_apply _).symm
  rw [e']
  exact φ.symm.isHomeomorph.comp (hv U)

open LineBordism.Over

/-- The field theory that agrees with `Φ` where the cores are empty and is zero elsewhere. -/
def LineFieldTheory.onEmpty (Φ : LineFieldTheory T I X g) : LineFieldTheory T I X g where
  obj A := (Φ.obj A).cut A.1.emptyLocus
  map φ := (Φ.map φ).cut φ.isFibrewise.1.mem_emptyLocus
  isPullback_map φ := (Φ.isPullback_map φ).cut _
  map_id φ h U x := Subtype.ext (Φ.map_id φ h U x.1)
  map_comp φ ψ χ h U x := Subtype.ext (Φ.map_comp φ ψ χ h U x.1)
  map_flip φ h U x := Subtype.ext (Φ.map_flip φ h U x.1)
  act B := (Φ.act B).cutRight _ B.emptyLocus_le_target
  one_act A U x := Subtype.ext <| by
    refine (congrArg (indicator A.1.refl.emptyLocus U • ·)
      (Φ.one_act A U x.1)).trans ?_
    rw [LineBordism.emptyLocus_refl]
    exact x.2
  glue_act {S A₀ A₁ A₂ B₁ B₂ B} k U x₂ x₁ e := Subtype.ext <| by
    change indicator B.emptyLocus U • (Φ.act B).app U (((T.pullback g).glue k).app U x₂ x₁) e.1 =
      indicator B₂.emptyLocus U • (Φ.act B₂).app U x₂
        (indicator B₁.emptyLocus U • (Φ.act B₁).app U x₁ e.1)
    rw [(Φ.act B₂).app_smul_right_even (parity_indicator _ U), smul_smul, indicator_mul,
      ← k.isGluing.emptyLocus_eq, Φ.glue_act k]
  map_act {S' S f A₀' A₁' A₀ A₁ B' B} φ φ₀ φ₁ h₀ h₁ U x e := Subtype.ext <| by
    change (Φ.map φ₁).app U (indicator B.emptyLocus U • (Φ.act B).app U x e.1) =
      indicator B'.emptyLocus _ • (Φ.act B').app _ (((T.pullback g).map φ).app U x)
        ((Φ.map φ₀).app U e.1)
    rw [(Φ.map φ₁).app_smul, pullback_indicator f φ.isFibrewise.mem_emptyLocus,
      Φ.map_act φ φ₀ φ₁ h₀ h₁]
  union {S A C D} w := (Φ.union w).cut _ _ _
  isTensor_union {S A C D} w := .of_real <| by
    rw [w.isUnion.1.emptyLocus_eq]
    exact (Φ.isTensor_union w).real.cut _ _
  union_comm {S A C D} w w' h h' U x y p q hx hy := Subtype.ext <| by
    have e := Φ.union_comm w w' h h' U x.1 y.1 p q (congrArg Subtype.val hx)
      (congrArg Subtype.val hy)
    exact (congrArg (indicator D.1.emptyLocus U • ·) e).trans (smul_comm _ _ _)
  union_assoc {S A₁ A₂ A₃ A₁₂ A₂₃ A} w₁₂ w w₂₃ w' h h' h'' U x y z := Subtype.ext <| by
    have h₁ : A.1.emptyLocus ≤ A₁₂.1.emptyLocus := w.isUnion.1.emptyLocus_eq ▸ inf_le_left
    have h₂ : A.1.emptyLocus ≤ A₂₃.1.emptyLocus := w'.isUnion.1.emptyLocus_eq ▸ inf_le_right
    change indicator A.1.emptyLocus U • (Φ.union w).app U
        (indicator A₁₂.1.emptyLocus U • (Φ.union w₁₂).app U x.1 y.1) z.1 =
      indicator A.1.emptyLocus U • (Φ.union w').app U x.1
        (indicator A₂₃.1.emptyLocus U • (Φ.union w₂₃).app U y.1 z.1)
    rw [(Φ.union w).app_smul_left, indicator_smul_of_le h₁,
      (Φ.union w').app_smul_right_even (parity_indicator _ U), indicator_smul_of_le h₂,
      Φ.union_assoc w₁₂ w w₂₃ w' h h' h'']
  map_union {S' S f A' C' D' A C D} w' w φ ψ χ h h' U x y := Subtype.ext <| by
    change (Φ.map χ).app U (indicator D.1.emptyLocus U • (Φ.union w).app U x.1 y.1) =
      indicator D'.1.emptyLocus _ • (Φ.union w').app _ ((Φ.map φ).app U x.1) ((Φ.map ψ).app U y.1)
    rw [(Φ.map χ).app_smul, pullback_indicator f χ.isFibrewise.1.mem_emptyLocus,
      Φ.map_union w' w φ ψ χ h h']
  act_union {S A₀ A₁ C₀ C₁ D₀ D₁ B C D} w w₀ w₁ h₁ h₂ h₃ h₄ U x x' e e' p q hx he :=
      Subtype.ext <| by
    change indicator D.emptyLocus U • (Φ.act D).app U (((T.pullback g).union w).app U x x')
        (indicator D₀.1.emptyLocus U • (Φ.union w₀).app U e.1 e'.1) =
      (-1 : ℤ) ^ (p * q) • indicator D₁.1.emptyLocus U • (Φ.union w₁).app U
        (indicator B.emptyLocus U • (Φ.act B).app U x e.1)
        (indicator C.emptyLocus U • (Φ.act C).app U x' e'.1)
    rw [(Φ.act D).app_smul_right_even (parity_indicator _ U),
      indicator_smul_of_le D.emptyLocus_le_source, (Φ.union w₁).app_smul_left,
      (Φ.union w₁).app_smul_right_even (parity_indicator _ U),
      Φ.act_union w w₀ w₁ h₁ h₂ h₃ h₄ U x x' e.1 e'.1 p q hx (congrArg Subtype.val he),
      smul_smul, smul_smul, indicator_mul, indicator_mul, inf_assoc,
      ← w.isUnion.emptyLocus_eq, inf_eq_right.2 D.emptyLocus_le_target, smul_comm]
  unit A h := ⟨Φ.unit A h, by
    change indicator A.1.emptyLocus ⊤ • Φ.unit A h = _
    rw [indicator_of_le A.1.emptyLocus_eq_top.ge, one_smul]⟩
  isFreeOn_unit A h := .of_real ((Φ.isFreeOn_unit A h).real.cut A.1.emptyLocus_eq_top)
    (Subtype.ext (Φ.isFreeOn_unit A h).1)
  map_unit φ h' h := Subtype.ext (Φ.map_unit φ h' h)
  unit_union {S A C D} w h φ h' U x := Subtype.ext <| by
    change (Φ.map φ).app U (indicator D.1.emptyLocus U •
      (Φ.union w).app U ((Φ.obj A).restrict le_top (Φ.unit A h)) x.1) = x.1
    rw [(Φ.map φ).app_smul, pullback_indicator _ φ.isFibrewise.1.mem_emptyLocus,
      Φ.unit_union w h φ h']
    exact x.2

theorem LineFieldTheory.isClosedValue_onEmpty (Φ : LineFieldTheory (constantTwist K Z) I X g)
    (M : LineFamily S) (hM : IsProperMap M.proj) (u : MapToManifold I X M.total)
    (h : Function.Surjective M.proj) : Φ.onEmpty.IsClosedValue M hM u 0 := by
  have h₀ : (closedBordism M hM).emptyLocus = ⊥ := eq_bot_iff.2 fun s hs => by
    obtain ⟨y, rfl⟩ := h s
    exact LineBordism.mem_emptyLocus.1 hs ⟨y, (core_closedBordism M hM).superset trivial⟩ rfl
  have h₁ : indicator (closedBordism M hM).emptyLocus ⊤ = (0 : S.functions ⊤) :=
    indicator_of_le_compl (h₀ ▸ fun _ _ h => h)
  refine Subtype.ext ?_
  change indicator (closedBordism M hM).emptyLocus ⊤ • _ = (0 : S.functions ⊤) • _
  rw [h₁, zero_smul, zero_smul]

end Supermanifold

end
