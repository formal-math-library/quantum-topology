import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LabelQuotient
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelIso
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramAction
import Canon.Other.Proofs.Knot.Tangle.ArcDiagramAction

/-!
# The radial arc diagram acts as the identity

The radial diagram filled with a smoothing is that smoothing up to naming its circles, and this
renaming carries each cobordism to the filled one: the action of the radial diagram is naturally
isomorphic to evaluation at its only hole.
-/

namespace Canon.ArcCode

open BarNatan BarNatan.ComponentData CategoryTheory Sum

variable {n : ℕ} (S T : Smoothing n)

theorem radial_orbit (o : Fin n) :
    Relation.EqvGen (Step [holePartner (fun _ : Fin 1 => S), (radial n).arc])
      (inr o) (inl ⟨0, o⟩ : Point (fun _ : Fin 1 => n) n) :=
  .rel _ _ ⟨(radial n).arc, by simp, rfl⟩

instance radial_isEmpty_holeLoop : IsEmpty ((radial n).HoleLoop fun _ => S) := ⟨fun C => by
  obtain ⟨x, hx⟩ := loopPoints_nonempty C
  rcases x with ⟨i, j⟩ | o
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine inr_notMem_loopPoints C j ?_
    rw [loopPoints_eq_orbitSet hx]
    exact mem_orbitSet.2 (.symm _ _ (radial_orbit S j))
  · exact inr_notMem_loopPoints C o hx⟩

theorem radial_rimEnd (o : Fin n) : (radial n).rimEnd (fun _ => S) o = S.arc o := by
  have h : Relation.EqvGen (Step [holePartner (fun _ : Fin 1 => S), (radial n).arc])
      (inr o : Point (fun _ : Fin 1 => n) n) (inr (S.arc o)) :=
    .trans _ _ _ (radial_orbit S o) (.trans _ (inl ⟨0, S.arc o⟩) _
      (.rel _ _ ⟨holePartner (fun _ : Fin 1 => S), by simp, rfl⟩)
      (.symm _ _ (radial_orbit S (S.arc o))))
  exact ((((radial n).eqvGen_inr_iff _).1 h).resolve_left (S.arc_ne o)).symm

theorem radial_matching : ((radial n).fillSmoothing fun _ => S).matching = S.matching := by
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with x | o
  · exact x.elim0
  · exact (congrArg inr (radial_rimEnd S o)).trans (Smoothing.inr_otherEnd S.matching o)

/-- The circle of a smoothing that a circle of its radial filling is. -/
def radialCircle : ((radial n).fillSmoothing fun _ => S).Circle → S.Circle :=
  Sum.elim (fun c => c.2) (Sum.elim isEmptyElim fun c => c.elim0)

/-- A smoothing and its radial filling have the same circles. -/
def radialEquiv : S.Circle ≃ ((radial n).fillSmoothing fun _ => S).Circle where
  toFun c := inl ⟨0, c⟩
  invFun := radialCircle S
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨i, c⟩ | C | c
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · exact isEmptyElim C
    · exact c.elim0

/-- The label of a cobordism that a label of its radial filling becomes. -/
def radialLabel : (radial n).FillLabel (fun _ => S) (fun _ => T) → Atom S T :=
  Sum.elim (Sum.map (radialCircle S) (Sum.map (radialCircle T) id)) fun x => inr (inr x.2)

variable {S T}

/-- The radial filling of a cobordism is its renamed copy. -/
theorem radial_fillComponents (f : Cobordism S T) :
    (radial n).fillComponents (fun _ => S) (fun _ => T) (fun _ => f.components) =
      f.components.map (ComponentData.map (atomMap (radialEquiv S) (radialEquiv T) id)) := by
  set e : Atom S T → Atom ((radial n).fillSmoothing fun _ => S)
      ((radial n).fillSmoothing fun _ => T) := atomMap (radialEquiv S) (radialEquiv T) id with he
  have hν : ∀ a, radialLabel S T (inl (e a)) = a := by rintro (c | c | x) <;> rfl
  have he' : ∀ a, e (radialLabel S T (inl a)) = a := by
    rintro (c | c | x)
    · exact congrArg inl ((radialEquiv S).apply_symm_apply c)
    · exact congrArg (inr ∘ inl) ((radialEquiv T).apply_symm_apply c)
    · rfl
  have hto : ∀ a, GluedTogether ((radial n).gluingPieces fun _ => f) a
      (inl (e (radialLabel S T a))) := by
    rintro (a | ⟨i, x⟩)
    · rw [he']
      exact fun _ _ => Iff.rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨p, hp, h₁, h₂⟩ := (radial n).exists_piece_of_point (fun _ => f) (inl ⟨0, x⟩)
      exact .of_mem hp h₁ h₂
  rw [(radial n).fillComponents_eq_map_comap (fun _ => f) (radialLabel S T)
    (fun a => ⟨_, hν a⟩) (fun z hz a ha b hb => ?_) fun a b h Q hQ => ?_]
  · have hmap : ((radial n).holePieces (fun _ => S) (fun _ => T) fun _ => f.components).map
        (ComponentData.map (radialLabel S T)) = f.components := by
      have h : ((Finset.univ : Finset (Fin 1)).val) = {0} := rfl
      rw [holePieces, h, Multiset.singleton_bind, Multiset.map_map]
      refine (Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id' _)
      rw [Function.comp_apply, ComponentData.map_map]
      exact ComponentData.ext ((Finset.image_congr fun a _ => by
        rcases a with c | c | x <;> rfl).trans Finset.image_id) rfl rfl
    rw [hmap, amalgamate_pointPieces_add fun a => ?_, (f.isSeparated).amalgamate_eq]
    · refine Multiset.map_congr rfl fun p _ => ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
      simp only [mem_comap_boundary, Function.comp_apply, map_boundary, Finset.mem_image]
      exact ⟨fun h => ⟨_, h, he' a⟩, fun ⟨b, hb, h⟩ => by rw [← h, hν]; exact hb⟩
    · exact Multiset.countP_pos.1 (by rw [f.countP_eq_one a]; exact Nat.one_pos)
  · rcases (radial n).mem_joiningPieces.1 hz with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
    · have key : ∀ a ∈ ({x, (radial n).arc x} : Finset (Point (fun _ : Fin 1 => n) n)),
          radialLabel S T ((radial n).pointLabel _ _ a) =
            inr (inr (Sum.elim (fun y => y.2) id x)) := by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · rcases a with a | a <;> rfl
        · rw [Finset.mem_singleton.1 ha]
          rcases x with x | x <;> rfl
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
      rw [key a ha', key b hb']
    · exact c.elim0
    · exact isEmptyElim C
    · exact isEmptyElim C
  · rw [hto a Q hQ, hto b Q hQ, h]

/-- The radial filling of a cobordism agrees with it up to the renaming cylinders. -/
theorem radial_relabel_comp (f : Cobordism S T) :
    (Cobordism.relabel (radialEquiv S) (radial_matching S)).comp
        ((radial n).fillCobordism fun _ => f) =
      f.comp (Cobordism.relabel (radialEquiv T) (radial_matching T)) :=
  Cobordism.relabel_comp_eq _ _ _ _ f _ (radial_fillComponents f)

variable (R : Type*) [CommRing R]

/-- The isomorphism between a smoothing and its radial filling. -/
noncomputable def radialIso (X : Fin 1 → UndottedCob R n) :
    ((radial n).cobFunctor R).obj X ≅ X 0 :=
  have h : X = fun _ => X 0 := funext fun i => congrArg X (Subsingleton.elim i 0)
  eqToIso (congrArg ((radial n).cobFunctor R).obj h) ≪≫
    UndottedCob.relabelIso (radialEquiv (X 0).smoothing).symm
      (radial_matching (X 0).smoothing).symm

variable {R}

/-- The radial diagram carries a combination of cobordisms to itself, up to renaming circles,
whatever local relations are imposed. -/
theorem radial_localComp {P : Set (LocalPicture R)} (x : LocalHom P S T) :
    localComp ((radial n).fillLocal P fun _ => x)
        (localClass _ (Cobordism.relabel (radialEquiv T).symm (radial_matching T).symm)) =
      localComp (localClass _ (Cobordism.relabel (radialEquiv S).symm (radial_matching S).symm))
        x := by
  let F := (radial n).fillLocal (S := fun _ => S) (T := fun _ => T) P
  have hF : ∀ y, F (fun _ => y) =
    F.toLinearMap (fun _ => (0 : LocalHom P S T)) 0 y :=
    fun y => congrArg F (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp)
  let ρ := fun U : Smoothing n => localClass P
    (Cobordism.relabel (radialEquiv U).symm (radial_matching U).symm)
  let L := (localComp.flip (ρ T)) ∘ₗ
    F.toLinearMap (fun _ => (0 : LocalHom P S T)) 0
  show localComp (F fun _ => x) (ρ T) = localComp (ρ S) x
  rw [hF]
  refine LinearMap.congr_fun (f := L) (g := localComp (ρ S)) (localHom_ext fun g => ?_) x
  show localComp (F.toLinearMap _ 0 (localClass _ g)) (ρ T) = localComp (ρ S) (localClass _ g)
  rw [← hF, fillLocal_localClass, localComp_localClass, localComp_localClass]
  refine congrArg (localClass _) ?_
  have h := congrArg (fun c => ((Cobordism.relabel (radialEquiv S).symm
      (radial_matching S).symm).comp c).comp
    (Cobordism.relabel (radialEquiv T).symm (radial_matching T).symm)) (radial_relabel_comp g)
  rw [← Cobordism.assoc (Cobordism.relabel (radialEquiv S).symm _)] at h
  rw [show (Cobordism.relabel (radialEquiv S).symm (radial_matching S).symm).comp
      (Cobordism.relabel (radialEquiv S) (radial_matching S)) = Cobordism.id _ from
    Cobordism.relabel_comp_symm (radialEquiv S).symm (radial_matching S).symm,
    Cobordism.id_comp] at h
  refine h.trans ?_
  rw [Cobordism.assoc, Cobordism.assoc, Cobordism.relabel_comp_symm, Cobordism.comp_id]

variable (R)

/-- The radial diagram acts as the identity, naturally in the cobordisms. -/
noncomputable def radialFunctorIso :
    (radial n).cobFunctor R ≅ CategoryTheory.Pi.eval (fun _ : Fin 1 => UndottedCob R n) 0 :=
  NatIso.ofComponents (radialIso R) fun {X Y} f => by
    obtain ⟨A, rfl⟩ : ∃ A, X = fun _ => A := ⟨X 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    obtain ⟨B, rfl⟩ : ∃ B, Y = fun _ => B := ⟨Y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    obtain ⟨g, rfl⟩ : ∃ g, (fun _ => g : (fun _ : Fin 1 => A) ⟶ fun _ => B) = f :=
      ⟨f 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    simp only [radialIso, eqToIso_refl]
    erw [Iso.refl_trans, Iso.refl_trans]
    exact Subtype.ext (radial_localComp g.1)

end Canon.ArcCode
