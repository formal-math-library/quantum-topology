import Canon.Lemmas.Supergeometry.Line.Cancel
import Canon.Lemmas.Supergeometry.Line.EmptyLocus
import Canon.Lemmas.Supergeometry.Line.GluingUnique
import Canon.Lemmas.Supergeometry.MapGluing
import Canon.Supergeometry.EuclideanLine.Twist

/-!
# The composition of bordisms over a manifold

## Main results

* `Supermanifold.LineBordism.Over.exists_gluing`: bordisms over a manifold can be glued.
* `Supermanifold.LineBordism.Over.Gluing.existsUnique_map`: two bordisms that are glued from the same
  bordisms are isomorphic by exactly one compatible map.
* `Supermanifold.LineBordism.Over.Map.exists_inverse`: maps that are the identity of the ends are
  invertible.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {M N S : Supermanifold.{0}}

/-- A morphism whose germ is compatible with maps to `X` is so on a neighbourhood. -/
theorem Germ.IsOver.exists_comp_eq {A : Set M.space} {B : Set N.space}
    {κ : {κ : LocalHom M N // A ⊆ κ.domain ∧ κ.image A ⊆ B}} {v' : MapToManifold I X M}
    {v : MapToManifold I X N} (h : Germ.IsOver (Quot.mk _ κ : Germ A B) v' v) :
    ∃ U : Opens M.space, A ⊆ U ∧ ∀ W ≤ U, ∃ hW : W ≤ κ.1.domain,
      v.comp (κ.1.map.comp (M.inclusion hW)) = v'.comp (M.incl W) := by
  obtain ⟨U, h, hA, e⟩ := Germ.isOver_mk_iff.1 h
  refine ⟨U, hA, fun W hW => ⟨hW.trans h, ?_⟩⟩
  rw [← inclusion_comp_inclusion hW h, ← Hom.comp_assoc, ← MapToManifold.comp_comp, e,
    MapToManifold.comp_comp, incl_comp_inclusion]

/-- **Bordisms over a manifold can be glued.** -/
theorem LineBordism.Over.exists_gluing {A₀ A₁ A₂ : LineObject.Over I X S} (B₁ : Over A₀ A₁)
    (B₂ : Over A₁ A₂) : ∃ B : Over A₀ A₂, Nonempty (Gluing B₁ B₂ B) := by
  obtain ⟨U₁, hU₁, h₁⟩ := B₁.isOver_outgoing.exists_comp_eq
  obtain ⟨U₂, hU₂, h₂⟩ := B₂.isOver_incoming.exists_comp_eq
  obtain ⟨M, φ, ψ, N, hN, h⟩ := exists_isPasted B₁.toLineBordism B₂.toLineBordism
    (N₀ := U₁ ⊓ U₂) (subset_inter hU₁ hU₂)
  obtain ⟨hN₁, e₁⟩ := h₁ N (hN.trans inf_le_left)
  obtain ⟨hN₂, e₂⟩ := h₂ N (hN.trans inf_le_right)
  obtain ⟨u, hu, hu'⟩ := exists_mapToManifold (a := φ.map) (b := ψ.map)
    (B₁.toTarget.comp (B₁.family.total.incl _)) (B₂.toTarget.comp (B₂.family.total.incl _))
    fun c => by
      have := h.existsUnique_hom (toReal _ (B₁.toTarget.parity_pullback c))
        (toReal _ (B₂.toTarget.parity_pullback c)) hN₁ hN₂ (toReal_comp_eq.2 (by
          rw [onGlobal_comp (toReal _ _), toReal_onGlobal]
          exact congrArg (fun v => v.pullback c) (e₁.trans e₂.symm)))
      rwa [toReal_comp, toReal_comp] at this
  exact ⟨⟨h.bordism, u, h.isGluing.2.1.1 ▸ Germ.IsOver.comp ⟨_, rfl, hu⟩ B₁.isOver_incoming,
    h.isGluing.2.1.2.1 ▸ Germ.IsOver.comp ⟨_, rfl, hu'⟩ B₂.isOver_outgoing⟩,
      ⟨_, _, h.isGluing, ⟨_, rfl, hu⟩, ⟨_, rfl, hu'⟩⟩⟩

/-- A germ is compatible with maps to `X` if it is so near each point. -/
theorem Germ.isOver_of_forall {B : Set M.space} {C : Set N.space}
    {χ : {χ : LocalHom M N // B ⊆ χ.domain ∧ χ.image B ⊆ C}} {v' : MapToManifold I X M}
    {v : MapToManifold I X N} (h : ∀ x ∈ B, ∃ (O : Opens M.space) (hO : O ≤ χ.1.domain), x ∈ O ∧
      v.comp (χ.1.map.comp (M.inclusion hO)) = v'.comp (M.incl O)) :
    Germ.IsOver (Quot.mk _ χ : Germ B C) v' v := by
  choose O hO hx e using h
  let U : Opens M.space := ⨆ x : B, O x.1 x.2
  have hU : U ≤ χ.1.domain := iSup_le fun x => hO x.1 x.2
  refine Germ.isOver_mk_iff.2 ⟨U, hU, fun x hxB => Opens.mem_iSup.2 ⟨⟨x, hxB⟩, hx x hxB⟩,
    MapToManifold.ext (AlgHom.ext fun c => ?_)⟩
  let r := toReal _ (v.parity_pullback c)
  let r' := toReal _ (v'.parity_pullback c)
  have hr {W : Opens M.space} (hW : W ≤ χ.1.domain)
      (e : v.comp (χ.1.map.comp (M.inclusion hW)) = v'.comp (M.incl W)) :
      r.comp (χ.1.map.comp (M.inclusion hW)) = r'.comp (M.incl W) := by
    refine toReal_comp_eq.2 ((congrArg (fun v => v.pullback c) e).trans ?_)
    exact (toReal_comp_eq (hf := v'.parity_pullback c)).1 rfl
  have key : r.comp (χ.1.map.comp (M.inclusion hU)) = r'.comp (M.incl U) := by
    refine Hom.ext_of_agreeAt fun x => ?_
    obtain ⟨y, hy⟩ := Opens.mem_iSup.1 x.2
    have h : LocalHom.AgreeNear {x.1} ⟨χ.1.domain, r.comp χ.1.map⟩ (.ofHom r') :=
      ⟨O y.1 y.2, hO y.1 y.2, le_top, singleton_subset_iff.2 hy, (hr _ (e y.1 y.2)).trans
        (congrArg r'.comp (incl_comp_inclusion le_top)).symm⟩
    exact (congrArg (fun k => Hom.AgreeAt _ (r'.comp k) x) (incl_comp_inclusion le_top)).mp
      (h.agreeAt hU le_top rfl)
  exact (toReal_comp_eq.1 key).trans ((toReal_comp_eq (hf := v'.parity_pullback c)).1 rfl).symm

/-- A germ is compatible with maps to `X` if it is so after two isometric germs whose images cover
its domain. -/
theorem Germ.isOver_of_cover {Y₁ Y₂ Y : LineFamily S} {A₁ : Set Y₁.total.space}
    {A₂ : Set Y₂.total.space} {B : Set Y.total.space} {C : Set N.space} {g₁ : Germ A₁ B}
    {g₂ : Germ A₂ B} (h₁ : LineFamily.IsIsometricGerm (.id S) Y₁ Y g₁)
    (h₂ : LineFamily.IsIsometricGerm (.id S) Y₂ Y g₂)
    (h : ∀ b, b ∈ range g₁.toFun ∨ b ∈ range g₂.toFun) {φ : Germ B C}
    {v₁ : MapToManifold I X Y₁.total} {v₂ : MapToManifold I X Y₂.total}
    {v' : MapToManifold I X Y.total} {v : MapToManifold I X N} (o₁ : g₁.IsOver v₁ v')
    (o₂ : g₂.IsOver v₂ v') (e₁ : (φ.comp g₁).IsOver v₁ v) (e₂ : (φ.comp g₂).IsOver v₂ v) :
    φ.IsOver v' v := by
  obtain ⟨χ, rfl⟩ := Quot.exists_rep φ
  have key {Y' : LineFamily S} {A : Set Y'.total.space} {g : Germ A B}
      (hg : LineFamily.IsIsometricGerm (.id S) Y' Y g) {u : MapToManifold I X Y'.total}
      (o : g.IsOver u v') (e : (Germ.comp (Quot.mk _ χ : Germ B C) g).IsOver u v) {x : B}
      (hx : x ∈ range g.toFun) : ∃ (O : Opens Y.total.space) (hO : O ≤ χ.1.domain), x.1 ∈ O ∧
        v.comp (χ.1.map.comp (Y.total.inclusion hO)) = v'.comp (Y.total.incl O) := by
    obtain ⟨κ, rfl, hκ⟩ := hg
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨U, hAU, hU⟩ := o.exists_comp_eq
    obtain ⟨U', hAU', hU'⟩ := Germ.IsOver.exists_comp_eq e
    obtain ⟨hW, eW⟩ := hU (U ⊓ U') inf_le_left
    obtain ⟨hW', eW'⟩ := hU' (U ⊓ U') inf_le_right
    obtain ⟨O, σ, hO, hσ⟩ := hκ.exists_section hW ⟨hAU a.2, hAU' a.2⟩
    obtain ⟨h, eh⟩ := LocalHom.exists_eq_comp_section hσ hW'
    refine ⟨O, h, hO, ?_⟩
    rw [eh, ← hσ, ← v.comp_comp, ← v'.comp_comp, eW, eW']
  exact Germ.isOver_of_forall fun x hx => (h ⟨x, hx⟩).elim (key h₁ o₁ e₁) (key h₂ o₂ e₂)

/-- **Glued bordisms over a manifold are unique**: between two bordisms that are glued from the same
bordisms there is exactly one map that is the identity of the ends and compatible with the maps of
these. -/
theorem LineBordism.Over.Gluing.existsUnique_map {A₀ A₁ A₂ : LineObject.Over I X S} {B₁ : Over A₀ A₁}
    {B₂ : Over A₁ A₂} {B B' : Over A₀ A₂} (g : Gluing B₁ B₂ B) (g' : Gluing B₁ B₂ B') :
    ∃! φ : Map (.id S) B B', φ.onSource = .id A₀.1 ∧ φ.onTarget = .id A₂.1 ∧
      φ.onFamily.comp g.first = g'.first ∧ φ.onFamily.comp g.second = g'.second := by
  obtain ⟨φ, ⟨h₀, h₂, e₁, e₂⟩, hu⟩ := g.isGluing.existsUnique_map g'.isGluing
  have hb := g.isGluing.bijective g'.isGluing e₁ e₂
  have hp := φ.isIsometric.proj_toFun
  refine ⟨⟨φ, ⟨h₀ ▸ Germ.isFibrewise_id _ _, h₂ ▸ Germ.isFibrewise_id _ _, fun s =>
    ⟨fun x hx => (hp x).trans hx, hb.1.injOn, fun y hy => ?_⟩⟩, ?_⟩, ⟨h₀, h₂, e₁, e₂⟩,
      fun ψ hψ => ?_⟩
  · obtain ⟨x, rfl⟩ := hb.2 y
    exact ⟨x, (hp x).symm.trans hy, rfl⟩
  · exact Germ.isOver_of_cover g.isGluing.1.1 g.isGluing.1.2 g.isGluing.cover g.isOver_first
      g.isOver_second (e₁ ▸ g'.isOver_first) (e₂ ▸ g'.isOver_second)
  · obtain ⟨ψ, _, _⟩ := ψ
    obtain rfl := hu ψ hψ
    rfl

/-- A map of bordisms over `X` that is the identity of the ends is invertible. -/
theorem LineBordism.Over.Map.exists_inverse {A₀ A₁ : LineObject.Over I X S} {B B' : Over A₀ A₁}
    (φ : Map (.id S) B B') (h₀ : φ.onSource = .id A₀.1) (h₁ : φ.onTarget = .id A₁.1) :
    ∃ ψ : Map (.id S) B' B, φ.toMap.comp ψ.toMap = .id _ ∧ ψ.toMap.comp φ.toMap = .id _ := by
  have hp := φ.isIsometric.proj_toFun
  have hb : Function.Bijective φ.onFamily.toFun := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · exact (φ.isFibrewise.2.2 _).injOn (x₁ := x) rfl
        ((hp y).symm.trans ((congrArg (fun z => B'.family.proj z.1) h).symm.trans (hp x))) h
    · obtain ⟨x, -, hx⟩ := (φ.isFibrewise.2.2 (B'.family.proj y)).surjOn (a := y) rfl
      exact ⟨x, hx⟩
  obtain ⟨ψ, hψ, e, e'⟩ := φ.isIsometric.exists_inverse B.isProperMap_core hb
  have h₀' := φ.incoming_comp
  have h₁' := φ.outgoing_comp
  rw [h₀] at h₀'
  rw [h₁] at h₁'
  have key {Y : LineObject S} {a : Germ (range Y.incl) B.core} {a' : Germ (range Y.incl) B'.core}
      (h : a'.comp (.id _) = φ.onFamily.comp a) : a.comp (.id _) = ψ.comp a' := by
    exact ((Germ.comp_id a).trans ((Germ.id_comp a).symm.trans
      ((congrArg (Germ.comp · a) e').symm.trans (Germ.comp_assoc ψ _ a)))).trans
        (congrArg ψ.comp (h.symm.trans (Germ.comp_id a')))
  exact ⟨⟨⟨ψ, hψ, .id _, .id _, key h₀', key h₁'⟩, ⟨Germ.isFibrewise_id _ _,
    Germ.isFibrewise_id _ _, Germ.isFibrewise_of_comp hψ.proj_toFun e' e⟩,
      .of_comp (e ▸ Germ.isOver_id _ _) φ.isOver⟩, LineBordism.Map.ext_onFamily e,
        LineBordism.Map.ext_onFamily e'⟩

end Supermanifold

end
