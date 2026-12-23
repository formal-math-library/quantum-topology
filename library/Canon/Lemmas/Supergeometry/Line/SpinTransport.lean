import Canon.Lemmas.Supergeometry.Fock.Copies
import Canon.Lemmas.Supergeometry.Line.SpinMaps

/-!
# Transport of the Fock spaces of bordisms

## Main definitions

* `Supermanifold.LineBordism.transport`: the transport from the Fock space of a bordism over one
  parameter to those over parameters near it.
-/

open TopologicalSpace Set Filter Topology FurtherTheory

noncomputable section

namespace Supermanifold

variable {S S' S'' : Supermanifold.{0}}

theorem exists_bijective_of_existsUnique {α β : Type*} {R : α → β → Prop} (h : ∀ x, ∃! y, R x y)
    (h' : ∀ y, ∃! x, R x y) : ∃ e : α → β, Function.Bijective e ∧ ∀ x y, R x y ↔ e x = y := by
  choose e he he' using h
  refine ⟨e, ⟨fun x x' hx => ?_, fun y => ?_⟩, fun x y => ⟨fun hy => (he' x y hy).symm, ?_⟩⟩
  · obtain ⟨z, -, hz⟩ := h' (e x)
    exact (hz x (he x)).trans (hz x' (hx ▸ he x')).symm
  · obtain ⟨x, hx, -⟩ := h' y
    exact ⟨x, (he' x y hx).symm⟩
  · rintro rfl
    exact he x

open LineFamily

namespace LineFamily

variable {Y' : LineFamily S'} {Y : LineFamily S} {A' : Set Y'.total.space} {A : Set Y.total.space}
  {f : Hom S' S} {φ : Germ A' A}

/-- Near each parameter the transport is a bijection of the components of the spin double cover. -/
theorem eventually_exists_bijective (c : IsFibrewiseConnected fun y : A => Y.proj y)
    (k : IsProperMap fun y : A => Y.proj y) (s : S.space) :
    ∀ᶠ t in 𝓝 s, ∃ e : Y.SpinComponents A s → Y.SpinComponents A t, Function.Bijective e ∧
      ∀ x y, IsNear x y ↔ e x = y :=
  (eventually_existsUnique_isNear (Spin.isFibrewiseConnected c) (Spin.isProperMap_proj k) s).mono
    fun _ h => exists_bijective_of_existsUnique h.1 h.2

theorem eventually_isNear_neg (c : IsFibrewiseConnected fun y : A => Y.proj y)
    (k : IsProperMap fun y : A => Y.proj y) (s : S.space) :
    ∀ᶠ t in 𝓝 s, ∀ (x : Y.SpinComponents A s) (y : Y.SpinComponents A t), IsNear x y →
      IsNear (-x) (-y) :=
  eventually_isNear_mapFibre (p' := Y.spinProj A) (p := Y.spinProj A) (f := id)
    (Spin.isFibrewiseConnected c) (Spin.isProperMap_proj k) (Spin.isFibrewiseConnected c)
    (Spin.isProperMap_proj k) continuous_neg continuous_id (fun _ => rfl) s

/-- Isometries commute with the transport. -/
theorem eventually_isNear_spinMap (hφ : IsIsometricGerm f Y' Y φ)
    (c' : IsFibrewiseConnected fun y : A' => Y'.proj y) (k' : IsProperMap fun y : A' => Y'.proj y)
    (c : IsFibrewiseConnected fun y : A => Y.proj y) (k : IsProperMap fun y : A => Y.proj y)
    (t : S'.space) : ∀ᶠ u in 𝓝 t, ∀ (x : Y'.SpinComponents A' t) (y : Y'.SpinComponents A' u),
      IsNear x y → IsNear (spinMap hφ t x) (spinMap hφ u y) :=
  eventually_isNear_mapFibre (Spin.isFibrewiseConnected c') (Spin.isProperMap_proj k')
    (Spin.isFibrewiseConnected c) (Spin.isProperMap_proj k) (Spin.continuous_map hφ)
    f.toContinuousMap.continuous (fun a => hφ.proj_toFun a.point) t

end LineFamily

theorem LineObject.eventually_sign_eq (Y : LineObject S) (s : S.space) :
    ∀ᶠ t in 𝓝 s, ∀ (x : Y.SpinComponents (range Y.incl) s) (y : Y.SpinComponents (range Y.incl) t),
      IsNear x y → (Y.points t).sign y = (Y.points s).sign x := by
  have h : IsLocallyConstant fun a : Y.Spin (range Y.incl) => Y.direction a.point :=
    (IsLocallyConstant.iff_continuous _).2 (Y.continuous_direction.comp Spin.continuous_point)
  filter_upwards [eventually_eq_of_isNear (Spin.isFibrewiseConnected Y.isFibrewiseConnected_core)
    (Spin.isProperMap_proj Y.isProperMap_proj_core) h s] with t ht x y hxy
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
  obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq y
  exact congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) (ht a b ha hb hxy).symm

namespace LineBordism

variable {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ Y₂ : LineObject S} (B : LineBordism Y₀ Y₁)

/-- The map `φ` of pieces is the transport. -/
structure IsTransport {s t : S.space} (φ : Fock.Bordism.Map (B.pieces s) (B.pieces t)) : Prop where
  isIso : φ.IsIso
  source : ∀ x y, IsNear (p := Y₀.spinProj (range Y₀.incl)) x y ↔ φ.onSource x = y
  target : ∀ x y, IsNear (p := Y₁.spinProj (range Y₁.incl)) x y ↔ φ.onTarget x = y
  piece : ∀ x y, IsNear (p := B.family.spinProj B.core) x y ↔ φ.onPiece x = y

/-- Near each parameter the transport is an isomorphism of the pieces of a bordism. -/
theorem eventually_exists_isTransport (s : S.space) : ∀ᶠ t in 𝓝 s,
    ∃ φ : Fock.Bordism.Map (B.pieces s) (B.pieces t), B.IsTransport φ := by
  filter_upwards [eventually_exists_bijective B.isFibrewiseConnected B.isProperMap_core s,
    eventually_exists_bijective Y₀.isFibrewiseConnected_core Y₀.isProperMap_proj_core s,
    eventually_exists_bijective Y₁.isFibrewiseConnected_core Y₁.isProperMap_proj_core s,
    eventually_isNear_neg B.isFibrewiseConnected B.isProperMap_core s,
    eventually_isNear_neg Y₀.isFibrewiseConnected_core Y₀.isProperMap_proj_core s,
    eventually_isNear_neg Y₁.isFibrewiseConnected_core Y₁.isProperMap_proj_core s,
    eventually_isNear_spinMap B.isIsometric_incoming Y₀.isFibrewiseConnected_core
      Y₀.isProperMap_proj_core B.isFibrewiseConnected B.isProperMap_core s,
    eventually_isNear_spinMap B.isIsometric_outgoing Y₁.isFibrewiseConnected_core
      Y₁.isProperMap_proj_core B.isFibrewiseConnected B.isProperMap_core s,
    Y₀.eventually_sign_eq s, Y₁.eventually_sign_eq s]
    with t ⟨e, he, h⟩ ⟨e₀, he₀, h₀⟩ ⟨e₁, he₁, h₁⟩ n n₀ n₁ i₀ i₁ s₀ s₁
  exact ⟨{ onSource := e₀
           onTarget := e₁
           onPiece := e
           source_neg := fun p => (h₀ _ _).1 (n₀ _ _ ((h₀ _ _).2 rfl))
           target_neg := fun p => (h₁ _ _).1 (n₁ _ _ ((h₁ _ _).2 rfl))
           piece_neg := fun p => (h _ _).1 (n _ _ ((h _ _).2 rfl))
           piece_source := fun p => ((h _ _).1 (i₀ _ _ ((h₀ _ _).2 rfl))).symm
           piece_target := fun p => ((h _ _).1 (i₁ _ _ ((h₁ _ _).2 rfl))).symm
           sign_source := fun p => s₀ _ _ ((h₀ _ _).2 rfl)
           sign_target := fun p => s₁ _ _ ((h₁ _ _).2 rfl) }, ⟨he₀, he₁, he⟩, h₀, h₁, h⟩

variable {B}

theorem IsTransport.comp {s t u : S.space} {φ : Fock.Bordism.Map (B.pieces s) (B.pieces t)}
    {ψ : Fock.Bordism.Map (B.pieces t) (B.pieces u)}
    {χ : Fock.Bordism.Map (B.pieces s) (B.pieces u)}
    (hφ : B.IsTransport φ) (hψ : B.IsTransport ψ) (hχ : B.IsTransport χ)
    (h : ∀ x y z, IsNear (p := B.family.spinProj B.core) (s := s) (t := t) x y →
      IsNear (p := B.family.spinProj B.core) (s := t) (t := u) y z →
        IsNear (p := B.family.spinProj B.core) (s := s) (t := u) x z) (x : (B.pieces s).Piece) :
    ψ.onPiece (φ.onPiece x) = χ.onPiece x :=
  ((hχ.piece _ _).1 (h _ _ _ ((hφ.piece _ _).2 rfl) ((hψ.piece _ _).2 rfl))).symm

variable (B) (n : ℤ)

/-- The Fock space of `n` copies of a bordism over a parameter. -/
abbrev Fock (s : S.space) : Type := ((B.pieces s).copies n).Space

open Classical in
/-- The transport from the Fock space over one parameter to those over parameters near it. -/
def transport (s t : S.space) : B.Fock n s →ₗ[ℝ] B.Fock n t :=
  if h : ∃ φ : Fock.Bordism.Map (B.pieces s) (B.pieces t), B.IsTransport φ then
    (h.choose_spec.isIso.copies n).iso.map
  else 0

variable {B}

theorem IsTransport.transport_eq {s t : S.space} {φ : Fock.Bordism.Map (B.pieces s) (B.pieces t)}
    (h : B.IsTransport φ) : B.transport n s t = (h.isIso.copies n).iso.map := by
  have h' : ∃ φ : Fock.Bordism.Map (B.pieces s) (B.pieces t), B.IsTransport φ := ⟨φ, h⟩
  refine (dif_pos h').trans (Fock.Iso.map_congr (congrArg (Fock.copy n) (funext fun x => ?_)))
  exact (h'.choose_spec.piece _ _).1 ((h.piece _ _).2 rfl)

variable (B)

theorem eventually_bijective_transport (s : S.space) :
    ∀ᶠ t in 𝓝 s, Function.Bijective (B.transport n s t) := by
  filter_upwards [B.eventually_exists_isTransport s] with t ⟨φ, hφ⟩
  rw [hφ.transport_eq n]
  exact Fock.Iso.bijective_map _

theorem eventually_transport_parity (s : S.space) : ∀ᶠ t in 𝓝 s, ∀ v : B.Fock n s,
    B.transport n s t (Fock.Pieces.parity _ v) = Fock.Pieces.parity _ (B.transport n s t v) := by
  filter_upwards [B.eventually_exists_isTransport s] with t ⟨φ, hφ⟩ v
  rw [hφ.transport_eq n]
  exact (Fock.Iso.parity_map _ _).symm

theorem eventually_transport_transport (s : S.space) : ∀ᶠ t in 𝓝 s, ∀ᶠ u in 𝓝 t,
    ∀ v : B.Fock n s, B.transport n t u (B.transport n s t v) = B.transport n s u v := by
  filter_upwards [B.eventually_exists_isTransport s,
    (B.eventually_exists_isTransport s).eventually_nhds,
    eventually_isNear_trans (Spin.isFibrewiseConnected B.isFibrewiseConnected)
      (Spin.isProperMap_proj B.isProperMap_core) s] with t ⟨φ, hφ⟩ h₁ h₂
  filter_upwards [h₁, h₂, B.eventually_exists_isTransport t] with u ⟨χ, hχ⟩ h ⟨ψ, hψ⟩ v
  rw [hφ.transport_eq n, hψ.transport_eq n, hχ.transport_eq n]
  refine Fock.Iso.map_map ?_ v
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (hφ.comp hψ hχ h x)

end LineBordism

end Supermanifold

end
