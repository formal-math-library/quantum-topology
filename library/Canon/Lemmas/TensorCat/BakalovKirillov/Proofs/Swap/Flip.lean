/-
The sphere with two holes as a standard sphere in two ways.
-/
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.TensorCat.BakalovKirillov.Basic
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.Swap.Rotation
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Existence

/-!
# The sphere with two holes in the other order

A sphere with two holes is a standard sphere in two ways, with the holes in either order and the
same two halves. For the ribbon structure which a modular functor induces on its labels the two
identifications of its space differ by the twist and the braiding.

## Main definitions

* `TensorCat.BakalovKirillov.flip P`: the standard sphere `P` with its holes in the other order.

## Main results

* `TensorCat.BakalovKirillov.RibbonData.sphereIso_flip`: the two identifications.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric Filter Topology
open BordismB BordismB.ParametrizedSurface BordismPresentation BordismPresentation.ModularFunctor
open Surface.Planar (turn turnHomeo halfTwist halfTwistHomeo)

noncomputable section

namespace TensorCat.BakalovKirillov

variable {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)

/-- A permutation of the standard order as one of the circles. -/
def orderPerm (s : Fin n ≃ Fin n) : S.index ≃ S.index :=
  P.order.symm.trans (s.trans P.order)

theorem orderPerm_order (s : Fin n ≃ Fin n) (k : Fin n) :
    orderPerm P s (P.order k) = P.order (s k) :=
  congrArg (fun j => P.order (s j)) (P.order.symm_apply_apply k)

/-- A homeomorphism of the Riemann sphere which moves the standard discs by translations. -/
theorem isDiscHomeo_sphereConj (P : StandardSphere S (n + 1)) {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {s : Fin (n + 1) ≃ Fin (n + 1)} (h : ∀ (k : Fin (n + 1)) (u : ℂ), ‖u‖ ≤ 1 / 2 →
      Φ (2 * (k : ℕ) + u : ℂ) = (2 * (s k : ℕ) + u : ℂ)) :
    IsDiscHomeo (orderPerm P s) (sphereConj P Φ) := by
  refine ⟨homeomorphPreserves_sphereConj P Φ (z₀ := 0) (g := fun u => 2 * (s 0 : ℕ) + u)
    ?_ ?_, fun i w hw => ?_⟩
  · exact (GenusZero.isOrientationPreservingAt_affine one_ne_zero (2 * (s 0 : ℕ)) 0).congr
      (Eventually.of_forall fun u => by simp only []; ring)
  · filter_upwards [closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    have := h 0 u (mem_closedBall_zero_iff.1 hu)
    simpa using this
  · obtain ⟨k, rfl⟩ := P.order.surjective i
    have hw' : ‖w / 2‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith [mem_closedBall_zero_iff.1 hw]
    rw [P.disc_eq k w hw, sphereConj_model, h k _ hw', orderPerm_order, P.disc_eq _ w hw]

/-- The full turn of the first hole. -/
def turnSphere : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (turnHomeo 0 (2 * Real.pi) (1 / 2) (3 / 5)).onePointCongr

/-- The half twist of the first two holes. -/
def twistSphere : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (((Homeomorph.addRight (-1)).trans halfTwistHomeo).trans (Homeomorph.addLeft 1)).onePointCongr

/-- The rotation which exchanges the two holes. -/
def rotation : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  exists_rotation.choose 1

theorem side_rotation (ξ : OnePoint ℂ) : side (rotation ξ) = side ξ :=
  exists_rotation.choose_spec.2.2.2.2 ξ

variable (P : StandardSphere S 2)

theorem isDiscHomeo_turnSphere :
    IsDiscHomeo (_root_.Equiv.refl S.index) (sphereConj P turnSphere) := by
  have h : orderPerm P (_root_.Equiv.refl _) = _root_.Equiv.refl S.index := by
    ext i
    exact P.order.apply_symm_apply i
  rw [← h]
  refine isDiscHomeo_sphereConj P fun k u hu => congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  fin_cases k
  · show turn 0 (2 * Real.pi) (1 / 2) (3 / 5) (2 * ((0 : ℕ) : ℂ) + u) = 2 * ((0 : ℕ) : ℂ) + u
    rw [Surface.Planar.turn_of_le (by norm_num) (by simpa using hu)]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    ring
  · show turn 0 (2 * Real.pi) (1 / 2) (3 / 5) (2 * ((1 : ℕ) : ℂ) + u) = 2 * ((1 : ℕ) : ℂ) + u
    refine Surface.Planar.turn_of_ge (by norm_num) ?_
    have h := norm_sub_norm_le (2 : ℂ) (-u)
    rw [Complex.norm_ofNat, norm_neg, sub_neg_eq_add] at h
    rw [Nat.cast_one, mul_one, sub_zero]
    linarith

theorem isDiscHomeo_twistSphere :
    IsDiscHomeo (orderPerm P (_root_.Equiv.swap 0 1)) (sphereConj P twistSphere) := by
  refine isDiscHomeo_sphereConj P fun k u hu => congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  fin_cases k
  · show 1 + halfTwist (2 * ((0 : ℕ) : ℂ) + u + -1) =
      2 * ((_root_.Equiv.swap (0 : Fin 2) 1 0 : Fin 2) : ℕ) + u
    rw [_root_.Equiv.swap_apply_left, Surface.Planar.halfTwist_left (by simpa using hu),
      Fin.val_one, Nat.cast_one, Nat.cast_zero]
    ring
  · show 1 + halfTwist (2 * ((1 : ℕ) : ℂ) + u + -1) =
      2 * ((_root_.Equiv.swap (0 : Fin 2) 1 1 : Fin 2) : ℕ) + u
    rw [_root_.Equiv.swap_apply_right, Surface.Planar.halfTwist_right]
    · rw [Fin.val_zero, Nat.cast_one, Nat.cast_zero]
      ring
    · refine le_of_eq_of_le (congrArg _ ?_) hu
      push_cast
      ring

theorem isDiscHomeo_rotation (t : unitInterval) :
    IsDiscHomeo (orderPerm P (_root_.Equiv.swap 0 1)) (sphereConj P (exists_rotation.choose t)) :=
  isDiscHomeo_sphereConj P fun k u hu => by
    have h := exists_rotation.choose_spec.2.2.2.1 t u hu
    fin_cases k
    · exact (congrArg (exists_rotation.choose t) (by simp)).trans (h.1.trans (by simp))
    · exact (congrArg (exists_rotation.choose t) (by simp)).trans (h.2.trans (by simp))

/-- **The half twist after the full turn is isotopic to the rotation.** -/
theorem isotopic_rotation :
    Isotopic (σ := orderPerm P (_root_.Equiv.swap 0 1))
      ⟨(sphereConj P turnSphere).trans (sphereConj P twistSphere),
        (isDiscHomeo_turnSphere P).trans (isDiscHomeo_twistSphere P)⟩
      ⟨sphereConj P rotation, isDiscHomeo_rotation P 1⟩ := by
  obtain ⟨hK, hK0, hKi, -, -⟩ := exists_rotation.choose_spec
  refine ⟨⟨fun p => P.model (exists_rotation.choose p.1 (P.model.symm p.2)),
    P.model.continuous.comp (hK.comp (continuous_fst.prodMk
      (P.model.symm.continuous.comp continuous_snd)))⟩, fun x => ?_, fun x => rfl,
    fun t => ⟨⟨_, isDiscHomeo_rotation P t⟩, fun x => rfl⟩⟩
  obtain ⟨ξ, rfl⟩ := P.model.surjective x
  show P.model (exists_rotation.choose 0 (P.model.symm (P.model ξ))) =
    sphereConj P twistSphere (sphereConj P turnSphere (P.model ξ))
  rw [sphereConj_model, sphereConj_model, P.model.symm_apply_apply]
  refine congrArg P.model ?_
  induction ξ using OnePoint.rec with
  | infty => exact hKi
  | coe z => exact (hK0 z).trans (congrArg ((↑) : ℂ → OnePoint ℂ) (by rw [sub_eq_add_neg]; rfl))

/-- **The standard sphere with its two holes in the other order** and the same two halves. -/
def flip : StandardSphere S 2 where
  order := (_root_.Equiv.swap 0 1).trans P.order
  model := rotation.trans P.model
  preserves z := ((P.preserves z).comp_homeomorph (P.model.continuous.comp
      OnePoint.continuous_coe).continuousAt (isDiscHomeo_rotation P 1).1).congr
    (Eventually.of_forall fun w => sphereConj_model P rotation w)
  disc_eq k w hw := by
    have h := (isDiscHomeo_rotation P 1).2 (P.order k) w hw
    rw [orderPerm_order, P.disc_eq k w hw] at h
    exact h.symm.trans (sphereConj_model P rotation _)

/-- Its halves are the same, as the rotation keeps the side. -/
theorem image_flip {p : ℝ → Prop} (q : SignType → Prop) (hq : q 0)
    (h : ∀ x, p x ↔ q (SignType.sign x)) :
    (flip P).model '' insert OnePoint.infty ((fun z : ℂ => (z : OnePoint ℂ)) '' {z | p z.im}) =
      P.model '' insert OnePoint.infty ((fun z : ℂ => (z : OnePoint ℂ)) '' {z | p z.im}) := by
  have e : insert OnePoint.infty ((fun z : ℂ => (z : OnePoint ℂ)) '' {z | p z.im}) =
      {ξ | q (side ξ)} := by
    ext ξ
    induction ξ using OnePoint.rec with
    | infty => exact iff_of_true (Or.inl rfl) hq
    | coe z => simp [h, side_coe]
  rw [e]
  refine (image_comp P.model rotation _).trans (congrArg _ (Subset.antisymm ?_ fun ξ hξ =>
    ⟨rotation.symm ξ, ?_, rotation.apply_symm_apply ξ⟩))
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact (congrArg q (side_rotation ξ)).mpr hξ
  · have := side_rotation (rotation.symm ξ)
    rw [rotation.apply_symm_apply] at this
    exact (congrArg q this).mp hξ

theorem lower_flip : (flip P).lower = P.lower :=
  image_flip P (p := (· ≤ 0)) (· ≤ 0) le_rfl fun _ => sign_nonpos_iff.symm

theorem upper_flip : (flip P).upper = P.upper :=
  image_flip P (p := (0 ≤ ·)) (0 ≤ ·) le_rfl fun _ => sign_nonneg_iff.symm

/-- The full turn of the first hole as a morphism of integer `0`. -/
def firstTurnMorphism : Morphism S S where
  perm := _root_.Equiv.refl _
  isotopyClass := Quot.mk _ ⟨_, isDiscHomeo_turnSphere P⟩
  weight := 0

/-- The half twist of the two holes as a morphism of integer `0`. -/
def twistMorphism : Morphism S S where
  perm := orderPerm P (_root_.Equiv.swap 0 1)
  isotopyClass := Quot.mk _ ⟨_, isDiscHomeo_twistSphere P⟩
  weight := 0

/-- The composite of the two has the integer `0`, as the sphere has no first cohomology. -/
theorem weight_comp : ((twistMorphism P).comp (firstTurnMorphism P)).weight = 0 := by
  have := subsingleton_cohomology_of_model P
  refine (congrArg (0 + 0 - ·) (LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem _
    (fun a _ b _ => ?_) fun x _ y hy _ => ?_)).trans (by norm_num)
  · rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]
  · rwa [Subsingleton.elim x y]

/-- It is represented by the rotation. -/
theorem isRepresentedBy_comp :
    ((twistMorphism P).comp (firstTurnMorphism P)).IsRepresentedBy (sphereConj P rotation) :=
  ⟨isDiscHomeo_rotation P 1, (Quot.sound (isotopic_rotation P)).symm⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {F : ModularFunctor C} {θ : 𝟭 C ≅ 𝟭 C} (D : RibbonData F θ)

/-- **The identifications for the two orders of the holes** differ by the twist and the braiding. -/
theorem RibbonData.sphereIso_flip {l : S.index → C} {V W : C}
    (hs : (List.ofFn fun k => l ((flip P).order k)) = [V, W])
    (ht : [W, V] = List.ofFn fun k => l (P.order k)) (x : (F.space S).obj l) :
    D.sphereIso P l x = D.sphereIso (flip P) l x ≫ eqToHom (congrArg tensorWord hs) ≫
      twistAt θ [] V [W] ≫ braidAt [] V W [] ≫ eqToHom (congrArg tensorWord ht) := by
  obtain ⟨y, rfl⟩ := (F.map ((twistMorphism P).comp (firstTurnMorphism P)) l).surjective x
  have hw : (List.ofFn fun k => l ((twistMorphism P).perm (P.order k))) = [V, W] := by
    rw [← hs]
    exact congrArg List.ofFn (funext fun k => congrArg l (orderPerm_order P _ k))
  have h1 := D.sphereIso_map P (flip P) _ _ (isRepresentedBy_comp P) (weight_comp P)
    (fun z => sphereConj_model P rotation z) (fun k => orderPerm_order P _ k) l (hw.trans hs.symm) y
  have h2 := D.twist P [] V [W] (firstTurnMorphism P) _ ⟨isDiscHomeo_turnSphere P, rfl⟩ rfl ?_
    (fun k => l ((twistMorphism P).perm k)) hw hw.symm y
  have h3 := D.braiding P P [] V W [] (twistMorphism P) _ ⟨isDiscHomeo_twistSphere P, rfl⟩ rfl ?_ l
    hw ht (F.map (firstTurnMorphism P) _ y)
  · refine ((congrArg (D.sphereIso P l)
      (F.map_comp (twistMorphism P) (firstTurnMorphism P) l y)).trans h3).trans ?_
    refine (congrArg (· ≫ _) h2).trans (Eq.trans ?_ (congrArg
      (· ≫ eqToHom (congrArg tensorWord hs) ≫ twistAt θ [] V [W] ≫ braidAt [] V W [] ≫
        eqToHom (congrArg tensorWord ht)) h1.symm))
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  · refine fun z => (sphereConj_model P _ z).trans
      (congrArg (fun w : ℂ => P.model (w : OnePoint ℂ)) ?_)
    show 1 + halfTwist (z + -1) = 2 * ((0 : ℕ) : ℂ) + 1 + halfTwist (z - (2 * ((0 : ℕ) : ℂ) + 1))
    rw [Nat.cast_zero, mul_zero, zero_add, sub_eq_add_neg]
  · refine fun z => (sphereConj_model P _ z).trans
      (congrArg (fun w : ℂ => P.model (w : OnePoint ℂ)) ?_)
    show turn 0 _ _ _ z = turn (2 * ((0 : ℕ) : ℂ)) _ _ _ z
    rw [Nat.cast_zero, mul_zero]

end TensorCat.BakalovKirillov
