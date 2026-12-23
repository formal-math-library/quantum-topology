import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Lemmas.Supergeometry.Line.ObjectMaps

/-!
# The groupoids of objects and bordisms

Over one parameter space, maps of objects or bordisms are invertible if they are bijective on the
cores.

## Main results

* `Supermanifold.LineObject.Map.exists_inverse`: the inverse of a map of objects.
* `Supermanifold.LineBordism.Over.Map.existsUnique_inverse`: the inverse of a map of bordisms over a
  manifold.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

variable {S : Supermanifold.{0}}

/-- A map of objects over one parameter space that is bijective on the cores is invertible. -/
theorem LineObject.Map.exists_inverse {Y Z : LineObject S} (φ : Map (.id S) Y Z)
    (h : Function.Bijective φ.germ.toFun) :
    ∃ ψ : Map (.id S) Z Y, φ.comp ψ = .id Z ∧ ψ.comp φ = .id Y := by
  obtain ⟨ψ, hψ, e, e'⟩ := φ.isIsometric.exists_inverse
    (LineBordism.core_refl Y ▸ Y.refl.isProperMap_core) h
  obtain ⟨ψ, rfl⟩ := Map.exists_of_cover (fun _ : Unit => φ) (fun y => ⟨(), h.2 y⟩) hψ
    (b := fun _ => .id Y) fun _ => e'
  exact ⟨ψ, Map.ext e, Map.ext e'⟩

namespace Germ

variable {L M : Supermanifold.{0}} {A : Set L.space} {B : Set M.space} {φ : Germ A B}

/-- A germ over one parameter space is fibrewise invertible on the points if and only if it is
bijective on them. -/
theorem isFibrewise_iff {p : Hom L S} {q : Hom M S} (h : ∀ x, q (φ.toFun x) = p x) :
    φ.IsFibrewise p q (.id S) ↔ Function.Bijective φ.toFun := by
  refine ⟨fun hφ => ⟨fun x y e => ?_, fun y => ?_⟩, fun hφ s =>
    ⟨fun x hx => (h x).trans hx, hφ.1.injOn, fun y hy => ?_⟩⟩
  · exact (hφ _).injOn (x₁ := x) rfl ((h y).symm.trans ((congrArg (fun z => q z.1) e).symm.trans
      (h x))) e
  · obtain ⟨x, -, hx⟩ := (hφ (q y)).surjOn (a := y) rfl
    exact ⟨x, hx⟩
  · obtain ⟨x, rfl⟩ := hφ.2 y
    exact ⟨x, (h x).symm.trans hy, rfl⟩

end Germ

namespace LineBordism

variable {Y₀ Y₁ Z₀ Z₁ : LineObject S} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}

/-- A map of bordisms over one parameter space that is bijective on the cores is invertible. -/
theorem Map.exists_inverse (φ : Map (.id S) B C) (h : φ.IsFibrewise) :
    ∃ ψ : Map (.id S) C B, φ.comp ψ = .id C ∧ ψ.comp φ = .id B := by
  obtain ⟨ψ, hψ, e, e'⟩ := φ.isIsometric.exists_inverse B.isProperMap_core
    ((Germ.isFibrewise_iff φ.isIsometric.proj_toFun).1 h.2.2)
  obtain ⟨ψ₀, h₀, -⟩ := φ.onSource.exists_inverse
    ((Germ.isFibrewise_iff φ.onSource.isIsometric.proj_toFun).1 h.1)
  obtain ⟨ψ₁, h₁, -⟩ := φ.onTarget.exists_inverse
    ((Germ.isFibrewise_iff φ.onTarget.isIsometric.proj_toFun).1 h.2.1)
  have key {Y Z : LineObject S} {φ₀ : LineObject.Map (.id S) Y Z}
      {ψ₀ : LineObject.Map (.id S) Z Y} (h₀ : φ₀.comp ψ₀ = .id Z) {i : Germ (range Y.incl) B.core}
      {j : Germ (range Z.incl) C.core} (hi : j.comp φ₀.germ = φ.onFamily.comp i) :
      i.comp ψ₀.germ = ψ.comp j := by
    have h : φ₀.germ.comp ψ₀.germ = .id _ := congrArg LineObject.Map.germ h₀
    rw [← Germ.id_comp i, ← e', Germ.comp_assoc ψ, ← hi, Germ.comp_assoc, Germ.comp_assoc, h,
      Germ.comp_id]
  exact ⟨⟨ψ, hψ, ψ₀, ψ₁, key h₀ φ.incoming_comp, key h₁ φ.outgoing_comp⟩, Map.ext_onFamily e,
    Map.ext_onFamily e'⟩

namespace Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {A₀ A₁ C₀ C₁ : LineObject.Over I X S} {B : Over A₀ A₁} {C : Over C₀ C₁}

/-- **Bordisms over a manifold and their maps form a groupoid**, over one parameter space. -/
theorem Map.existsUnique_inverse (φ : Map (.id S) B C) :
    ∃! ψ : Map (.id S) C B, φ.comp ψ = .id C ∧ ψ.comp φ = .id B := by
  obtain ⟨ψ, h, h'⟩ := φ.toMap.exists_inverse φ.isFibrewise
  have e : φ.onFamily.comp ψ.onFamily = .id _ := congrArg LineBordism.Map.onFamily h
  have e' : ψ.onFamily.comp φ.onFamily = .id _ := congrArg LineBordism.Map.onFamily h'
  refine ⟨⟨ψ, ⟨?_, ?_, ?_⟩, .of_comp (e ▸ Germ.isOver_id _ _) φ.isOver⟩, ⟨Map.toMap_injective h,
    Map.toMap_injective h'⟩, fun χ hχ => ?_⟩
  · exact Germ.isFibrewise_of_comp ψ.onSource.isIsometric.proj_toFun
      (congrArg (fun φ => φ.onSource.germ) h') (congrArg (fun φ => φ.onSource.germ) h)
  · exact Germ.isFibrewise_of_comp ψ.onTarget.isIsometric.proj_toFun
      (congrArg (fun φ => φ.onTarget.germ) h') (congrArg (fun φ => φ.onTarget.germ) h)
  · exact Germ.isFibrewise_of_comp ψ.isIsometric.proj_toFun e' e
  · have k : χ.onFamily.comp φ.onFamily = .id _ := congrArg (fun φ => φ.onFamily) hχ.2
    have k' : χ.onFamily = ψ.onFamily := by
      rw [← Germ.comp_id χ.onFamily, ← e, ← Germ.comp_assoc, k, Germ.id_comp]
    exact Map.toMap_injective (Map.ext_onFamily k')

end Over

end LineBordism

end Supermanifold

end
