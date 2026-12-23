import Canon.Lemmas.Supergeometry.Line.BordismPullback
import Canon.Lemmas.Supergeometry.Line.MapGroupoid

/-!
# Bordisms are fibred over the parameters

Bordisms over a manifold have pullbacks along all morphisms of parameter spaces.  Every map of
bordisms over a manifold makes its source the pullback of its target.

## Main results

* `Supermanifold.LineBordism.Over.exists_map`: pullbacks exist.
* `Supermanifold.LineBordism.Over.Map.existsUnique_comp_eq`: the source of a map is the pullback of
  its target.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

variable {S'' S' S : Supermanifold.{0}} {f : Hom S' S} {g : Hom S'' S'}

namespace Germ

variable {L M N : Supermanifold.{0}} {A : Set L.space} {B : Set M.space} {C : Set N.space}

/-- If the composite of two germs and the second of them are fibrewise invertible, then so is the
first. -/
theorem IsFibrewise.of_comp {p'' : Hom L S''} {p' : Hom M S'} {p : Hom N S} {ψ : Germ B C}
    {φ : Germ A B} (h : (ψ.comp φ).IsFibrewise p'' p (f.comp g)) (hψ : ψ.IsFibrewise p' p f)
    (hφ : ∀ x, p' (φ.toFun x) = g (p'' x)) : φ.IsFibrewise p'' p' g := fun s => by
  have hs := h s
  rw [show (ψ.comp φ).toFun = ψ.toFun ∘ φ.toFun from funext (toFun_comp ψ φ)] at hs
  refine ⟨fun x hx => (hφ x).trans (congrArg g hx), hs.injOn.of_comp, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hs.surjOn ((hψ (g s)).mapsTo hy)
  exact ⟨x, hx, (hψ (g s)).injOn ((hφ x).trans (congrArg g hx)) hy hxy⟩

/-- The germ of the projection of a fibre product is fibrewise invertible. -/
theorem isFibrewise_germ {p' : Hom M S'} {p : Hom N S} {φ : Hom M N} (h : IsProductOn f p ⊤ p' φ)
    (hφ : ∀ x, x ∈ B ↔ φ x ∈ C) : (φ.germ fun x => (hφ x).1).IsFibrewise p' p f := fun s => by
  have hp (x) : p (φ x) = f (p' x) := congrArg (fun k : Hom M S => k x) h.comm.symm
  refine ⟨fun x hx => (hp x.1).trans (congrArg f hx), fun x hx y hy e => Subtype.ext ?_,
    fun y hy => ?_⟩
  · exact (h.existsUnique_point s (φ y.1) ((hp y.1).trans (congrArg f hy))).unique
      ⟨hx, congrArg Subtype.val e⟩ ⟨hy, rfl⟩
  · obtain ⟨x, ⟨hx, hx'⟩, -⟩ := h.existsUnique_point s y.1 hy
    exact ⟨⟨x, (hφ x).2 (hx' ▸ y.2)⟩, hx, Subtype.ext hx'⟩

end Germ

namespace LineBordism

variable {Y₀'' Y₁'' : LineObject S''} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
  {B'' : LineBordism Y₀'' Y₁''} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}

/-- Through a map of bordisms that consists of projections of fibre products all other maps to its
target factor in exactly one way. -/
theorem Map.existsUnique_comp_eq {φ₀ : LineFamily.Isometry f Y₀'.toLineFamily Y₀.toLineFamily}
    {φ₁ : LineFamily.Isometry f Y₁'.toLineFamily Y₁.toLineFamily} {j₀ : Hom Y₀'.core Y₀.core}
    {j₁ : Hom Y₁'.core Y₁.core} (h₀ : LineObject.IsPullback φ₀ j₀)
    (h₁ : LineObject.IsPullback φ₁ j₁) {φ : LineFamily.Isometry f B'.family B.family}
    (h : ∀ x, x ∈ B'.core ↔ φ.map x ∈ B.core)
    (hφ : IsProductOn f B.family.proj ⊤ B'.family.proj φ.map) {π : Map f B' B}
    (hπ : π.onFamily = φ.map.germ fun x => (h x).1) (hπ₀ : π.onSource = h₀.map)
    (hπ₁ : π.onTarget = h₁.map) (χ : Map (f.comp g) B'' B) :
    ∃! ψ : Map g B'' B', π.comp ψ = χ := by
  obtain ⟨ψ, hψ, e⟩ := LineFamily.IsIsometricGerm.exists_comp_eq hφ (fun x => (h x).1)
    (fun x => (h x).2) χ.isIsometric
  rw [← hπ] at e
  obtain ⟨ψ₀, e₀, -⟩ := h₀.existsUnique_comp_eq χ.onSource
  obtain ⟨ψ₁, e₁, -⟩ := h₁.existsUnique_comp_eq χ.onTarget
  rw [← hπ₀] at e₀
  rw [← hπ₁] at e₁
  have ext {Z : LineFamily S''} {C : Set Z.total.space} {κ κ' : Germ C B'.core}
      (hκ : LineFamily.IsIsometricGerm g Z B'.family κ)
      (hκ' : LineFamily.IsIsometricGerm g Z B'.family κ')
      (e : π.onFamily.comp κ = π.onFamily.comp κ') : κ = κ' :=
    LineFamily.IsIsometricGerm.ext hφ (fun x => (h x).1) hκ hκ' (hπ ▸ e)
  have key {Z'' : LineObject S''} {Z' : LineObject S'} {Z : LineObject S}
      {i'' : Germ (range Z''.incl) B''.core} {i' : Germ (range Z'.incl) B'.core}
      {i : Germ (range Z.incl) B.core} {χ' : LineObject.Map (f.comp g) Z'' Z}
      {ψ' : LineObject.Map g Z'' Z'} {π' : LineObject.Map f Z' Z}
      (h'' : LineFamily.IsIsometricGerm (.id S'') Z''.toLineFamily B''.family i'')
      (h' : LineFamily.IsIsometricGerm (.id S') Z'.toLineFamily B'.family i')
      (hi : i.comp π'.germ = π.onFamily.comp i') (hχ : i.comp χ'.germ = χ.onFamily.comp i'')
      (e' : π'.comp ψ' = χ') : i'.comp ψ'.germ = ψ.comp i'' := by
    have h₂ : π'.germ.comp ψ'.germ = χ'.germ := congrArg LineObject.Map.germ e'
    refine ext (h'.comp ψ'.isIsometric) (hψ.comp h'') ?_
    rw [← Germ.comp_assoc, ← hi, Germ.comp_assoc, h₂, hχ, ← e, Germ.comp_assoc]
  exact ⟨⟨ψ, hψ, ψ₀, ψ₁, key ⟨_, rfl, B''.isIsometry_source⟩ ⟨_, rfl, B'.isIsometry_source⟩
    π.incoming_comp χ.incoming_comp e₀, key ⟨_, rfl, B''.isIsometry_target⟩
      ⟨_, rfl, B'.isIsometry_target⟩ π.outgoing_comp χ.outgoing_comp e₁⟩, Map.ext_onFamily e,
        fun ψ' e' => Map.ext_onFamily (ext ψ'.isIsometric hψ
          ((congrArg Map.onFamily e').trans e.symm))⟩

namespace Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- A bordism over `X` with parameters in `S` has a pullback along every morphism to `S`. -/
theorem exists_map (f : Hom S' S) {A₀ A₁ : LineObject.Over I X S} (B : Over A₀ A₁) :
    ∃ (A₀' A₁' : LineObject.Over I X S') (B' : Over A₀' A₁') (π : Map f B' B),
      ∀ {S'' : Supermanifold.{0}} {g : Hom S'' S'} {A₀'' A₁'' : LineObject.Over I X S''}
        {B'' : Over A₀'' A₁''} (χ : Map (f.comp g) B'' B), ∃! ψ : Map g B'' B', π.comp ψ = χ := by
  obtain ⟨Y₀', φ₀, j₀, h₀⟩ := A₀.1.exists_pullback f
  obtain ⟨Y₁', φ₁, j₁, h₁⟩ := A₁.1.exists_pullback f
  obtain ⟨B', φ, h, hφ, hi, ho⟩ := exists_pullback h₀ h₁ B.toLineBordism
  have key {M N : Supermanifold.{0}} {k : Hom M N} {C : Set M.space} {D : Set N.space}
      (hk : MapsTo k C D) (v : MapToManifold I X N) : (k.germ hk).IsOver (v.comp k) v :=
    ⟨_, rfl, (v.comp_comp _ _).symm⟩
  have hB := key (fun x => (h x).1) B.toTarget
  let C : Over (⟨Y₀', A₀.2.comp φ₀.map⟩ : LineObject.Over I X S') ⟨Y₁', A₁.2.comp φ₁.map⟩ :=
    ⟨B', B.toTarget.comp φ.map, .of_comp (hi ▸ B.isOver_incoming.comp (key h₀.mapsTo A₀.2)) hB,
      .of_comp (ho ▸ B.isOver_outgoing.comp (key h₁.mapsTo A₁.2)) hB⟩
  let π : Map f C B := ⟨⟨_, ⟨_, rfl, φ.isIsometry⟩, h₀.map, h₁.map, hi, ho⟩,
    ⟨Germ.isFibrewise_germ h₀.isProductOn h₀.mem_core,
      Germ.isFibrewise_germ h₁.isProductOn h₁.mem_core, Germ.isFibrewise_germ hφ h⟩, hB⟩
  refine ⟨_, _, _, π, fun {S'' g A₀'' A₁'' B''} χ => ?_⟩
  obtain ⟨ψ, e, hψ⟩ := LineBordism.Map.existsUnique_comp_eq h₀ h₁ h hφ (π := π.toMap) rfl rfl rfl
    χ.toMap
  have h' : (π.toMap.comp ψ).IsFibrewise := e ▸ χ.isFibrewise
  have hX : (π.toMap.comp ψ).onFamily.IsOver B''.toTarget B.toTarget := e ▸ χ.isOver
  exact ⟨⟨ψ, ⟨.of_comp (ψ := π.onSource.germ) h'.1 π.isFibrewise.1
    ψ.onSource.isIsometric.proj_toFun, .of_comp (ψ := π.onTarget.germ) h'.2.1 π.isFibrewise.2.1
      ψ.onTarget.isIsometric.proj_toFun, .of_comp (ψ := π.onFamily) h'.2.2 π.isFibrewise.2.2
        ψ.isIsometric.proj_toFun⟩, .of_comp (ψ := π.onFamily) hX π.isOver⟩, Map.toMap_injective e,
          fun ψ' e => Map.toMap_injective (hψ _ (congrArg Map.toMap e))⟩

variable {A₀'' A₁'' : LineObject.Over I X S''} {A₀' A₁' : LineObject.Over I X S'}
  {A₀ A₁ : LineObject.Over I X S} {B'' : Over A₀'' A₁''} {B' : Over A₀' A₁'} {B : Over A₀ A₁}

/-- **A map of bordisms makes its source a pullback of its target**: all other maps to its target
factor through it in exactly one way. -/
theorem Map.existsUnique_comp_eq (φ : Map f B' B) (χ : Map (f.comp g) B'' B) :
    ∃! ψ : Map g B'' B', φ.comp ψ = χ := by
  obtain ⟨_, _, B₀, π, hπ⟩ := exists_map f B
  obtain ⟨θ, hθ, -⟩ := hπ (g := .id S') φ
  obtain ⟨θ', ⟨h₁, h₂⟩, -⟩ := θ.existsUnique_inverse
  obtain ⟨ψ, hψ, hψ'⟩ := hπ χ
  have e : π.onFamily.comp θ.onFamily = φ.onFamily := congrArg (fun φ => φ.onFamily) hθ
  have e₁ : θ.onFamily.comp θ'.onFamily = .id _ := congrArg (fun φ => φ.onFamily) h₁
  have e₂ : θ'.onFamily.comp θ.onFamily = .id _ := congrArg (fun φ => φ.onFamily) h₂
  refine ⟨θ'.comp ψ, Map.toMap_injective (LineBordism.Map.ext_onFamily ?_), fun ψ' h =>
    Map.toMap_injective (LineBordism.Map.ext_onFamily ?_)⟩
  · change φ.onFamily.comp (θ'.onFamily.comp ψ.onFamily) = _
    rw [← e, Germ.comp_assoc, ← Germ.comp_assoc θ.onFamily, e₁, Germ.id_comp]
    exact congrArg (fun φ => φ.onFamily) hψ
  · have h' : θ.comp ψ' = ψ := hψ' _ (Map.toMap_injective (LineBordism.Map.ext_onFamily
      ((Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) e).trans
        (congrArg (fun φ => φ.onFamily) h)))))
    rw [← h']
    exact ((Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) e₂).trans
      (Germ.id_comp _))).symm

end Over

end LineBordism

end Supermanifold

end
