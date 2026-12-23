/-
Cones over the empty diagram: the cone space is the ambient simplicial set.
-/
import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Cones over a diagram of empty shape

Mapping spaces, and with them initial and terminal vertices, are carried along isomorphisms of
simplicial sets.  Over a diagram `p : K ⟶ X` whose shape `K` is an initial simplicial set, the
apex map `coneSpace p ⟶ X` is an isomorphism: a cone over the empty diagram is its apex.  So a
vertex of the cone space is terminal, or initial, exactly when its apex is so in `X`, and every
vertex of `X` is the apex of a cone.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet

/-- The map of mapping spaces `Map(a, b) ⟶ Map(f a, f b)` induced by a map `f`. -/
noncomputable def homSpaceCongrHom {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

/-- An isomorphism of simplicial sets induces isomorphisms of mapping spaces. -/
instance isIso_homSpaceCongrHom {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) :
    IsIso (homSpaceCongrHom f a b) := by
  unfold homSpaceCongrHom
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{u})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

/-- An isomorphism `e : P ≅ Q` carries the terminal vertices of `P` onto those of `Q`. -/
theorem isHomTerminal_iff_of_iso {P Q : SSet.{u}} (e : P ≅ Q) (v : P _⦋0⦌) :
    IsHomTerminal Q (e.hom.app _ v) ↔ IsHomTerminal P v := by
  constructor
  · intro h w
    exact (trivialFibrations_toUnit_iff_of_iso (asIso (homSpaceCongrHom e.hom w v))).2
      (h (e.hom.app _ w))
  · intro h w
    obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
      ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
    exact (trivialFibrations_toUnit_iff_of_iso (asIso (homSpaceCongrHom e.hom w v))).1 (h w)

/-- An isomorphism `e : P ≅ Q` carries the initial vertices of `P` onto those of `Q`. -/
theorem isHomInitial_iff_of_iso {P Q : SSet.{u}} (e : P ≅ Q) (v : P _⦋0⦌) :
    IsHomInitial Q (e.hom.app _ v) ↔ IsHomInitial P v := by
  constructor
  · intro h w
    exact (trivialFibrations_toUnit_iff_of_iso (asIso (homSpaceCongrHom e.hom v w))).2
      (h (e.hom.app _ w))
  · intro h w
    obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
      ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
    exact (trivialFibrations_toUnit_iff_of_iso (asIso (homSpaceCongrHom e.hom v w))).1 (h w)

/-- The simplicial set of maps out of an initial simplicial set is terminal. -/
noncomputable def isTerminalIhomOfIsInitial {K : SSet.{u}} (hK : IsInitial K) (Y : SSet.{u}) :
    IsTerminal ((ihom K).obj Y) :=
  IsTerminal.ofIso isTerminalTensorUnit (powZero (C := SSet.{u}) (B := Y) hK).symm

/-- Over a diagram of initial shape, the apex map of the cone space is an isomorphism. -/
theorem isIso_coneSpace_snd_of_isInitial {K X : SSet.{u}} (hK : IsInitial K) (p : K ⟶ X) :
    IsIso (pullback.snd _ _ : coneSpace p ⟶ X) := by
  have : IsIso (lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))) :=
    isIso_of_isTerminal (isTerminalIhomOfIsInitial hK _)
      (IsTerminal.ofUniqueHom
        (fun W => lift ((isTerminalIhomOfIsInitial hK _).from W)
          ((isTerminalIhomOfIsInitial hK _).from W))
        fun _ _ => CartesianMonoidalCategory.hom_ext _ _
          ((isTerminalIhomOfIsInitial hK _).hom_ext _ _)
          ((isTerminalIhomOfIsInitial hK _).hom_ext _ _)) _
  infer_instance

/-- Over a diagram of initial shape, every vertex of `X` is the apex of a cone. -/
theorem exists_coneApex_eq_of_isInitial {K X : SSet.{u}} (hK : IsInitial K) (p : K ⟶ X)
    (x : X _⦋0⦌) : ∃ c : (coneSpace p) _⦋0⦌, coneApex c = x := by
  have := isIso_coneSpace_snd_of_isInitial hK p
  exact ⟨(inv (pullback.snd _ _ : coneSpace p ⟶ X)).app _ x,
    (asIso (pullback.snd _ _ : coneSpace p ⟶ X)).inv_hom_id_app_apply _ x⟩

/-- Over a diagram of initial shape, a cone is a terminal vertex of the cone space exactly when
its apex is a terminal vertex of `X`. -/
theorem isHomTerminal_coneSpace_iff_of_isInitial {K X : SSet.{u}} (hK : IsInitial K) (p : K ⟶ X)
    (c : (coneSpace p) _⦋0⦌) : IsHomTerminal (coneSpace p) c ↔ IsHomTerminal X (coneApex c) := by
  have := isIso_coneSpace_snd_of_isInitial hK p
  exact (isHomTerminal_iff_of_iso (asIso (pullback.snd _ _ : coneSpace p ⟶ X)) c).symm

/-- Over a diagram of initial shape, a cone is an initial vertex of the cone space exactly when
its apex is an initial vertex of `X`. -/
theorem isHomInitial_coneSpace_iff_of_isInitial {K X : SSet.{u}} (hK : IsInitial K) (p : K ⟶ X)
    (c : (coneSpace p) _⦋0⦌) : IsHomInitial (coneSpace p) c ↔ IsHomInitial X (coneApex c) := by
  have := isIso_coneSpace_snd_of_isInitial hK p
  exact (isHomInitial_iff_of_iso (asIso (pullback.snd _ _ : coneSpace p ⟶ X)) c).symm

end SSet
