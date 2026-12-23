/-
The sphere value as a pairing of the two 2-cells of a cycle on the sphere.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.FixedNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereChoices
import Canon.Lemmas.TensorCat.UnitSummand

/-!
# The pairing of two 2-cells on the sphere is nondegenerate

Let a decomposition of the sphere have two 2-cells, every edge lying between them.  It is a
cycle, and the sphere value pairs the vertices of the graphs in the two cells.  Erasing the
vertices of the cycle bundles the strands into one loop, where a morphism on the strand slides
to the other vertex, so a nonzero vertex in one cell has a partner in the other with a nonzero
value.

## Main results

* `exists_sphereValue_ne_zero_of_rot_rot`: maps with two 2-cells and vertices of valency two.
* `eq_zero_of_sphereValue_mk_eq_zero`: the nondegeneracy.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB

namespace ShortProofs.TuraevViroExtended

section Leg

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- A nonzero morphism into the dual of an object is the dual of a morphism out of it that has
a section. -/
theorem exists_section_of_ne_zero_dual {Z : C} {g : 𝟙_ C ⟶ (Zᘁ : C)} (hg : g ≠ 0) :
    ∃ (s : 𝟙_ C ⟶ Z) (p : Z ⟶ 𝟙_ C), s ≫ p = 𝟙 (𝟙_ C) ∧
      g = (unitDualIso C).inv ≫ (show unitDual C ⟶ (Zᘁ : C) from toSource false p) := by
  let p : Z ⟶ 𝟙_ C := (λ_ Z).inv ≫ g ▷ Z ≫ ε_ Z (Zᘁ : C)
  have hp : (show unitDual C ⟶ (Zᘁ : C) from toSource false p) =
      (unitDualIso C).hom ≫ g := by
    apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := Z) (B' := (Zᘁ : C))
    rw [toSource_false_whiskerRight_comp_evaluation, comp_whiskerRight, Category.assoc]
    change unitDual C ◁ p ≫ ε_ (𝟙_ C) (unitDual C) = _
    rw [← unitDualIso_hom_whiskerRight_comp, whisker_exchange_assoc]
    simp [p, unitors_inv_equal]
  obtain ⟨q, hq⟩ := exists_comp_eq_id_of_unit_hom_ne_zero k (X := (Zᘁ : C)) (η := g) hg
  refine ⟨η_ Z (Zᘁ : C) ≫ Z ◁ q ≫ (ρ_ Z).hom, p, ?_, by rw [hp, Iso.inv_hom_id_assoc]⟩
  calc
    (η_ Z (Zᘁ : C) ≫ Z ◁ q ≫ (ρ_ Z).hom) ≫ p =
        𝟙 _ ⊗≫ (𝟙_ C ◁ (η_ Z (Zᘁ : C) ≫ Z ◁ q) ≫ g ▷ (Z ⊗ 𝟙_ C)) ⊗≫
          ε_ Z (Zᘁ : C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      dsimp only [p]
      monoidal
    _ = 𝟙 _ ⊗≫ (g ▷ 𝟙_ C ≫ (Zᘁ : C) ◁ (η_ Z (Zᘁ : C) ≫ Z ◁ q)) ⊗≫
          ε_ Z (Zᘁ : C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ g ▷ 𝟙_ C ⊗≫ (Zᘁ : C) ◁ η_ Z (Zᘁ : C) ⊗≫
          (((Zᘁ : C) ⊗ Z) ◁ q ≫ ε_ Z (Zᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ g ▷ 𝟙_ C ⊗≫ (Zᘁ : C) ◁ η_ Z (Zᘁ : C) ⊗≫
          (ε_ Z (Zᘁ : C) ▷ (Zᘁ : C) ≫ 𝟙_ C ◁ q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ g ▷ 𝟙_ C ⊗≫ ((Zᘁ : C) ◁ η_ Z (Zᘁ : C) ⊗≫ ε_ Z (Zᘁ : C) ▷ (Zᘁ : C)) ⊗≫
          𝟙_ C ◁ q ⊗≫ 𝟙 _ := by
      monoidal
    _ = g ≫ q := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal
    _ = _ := hq

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- The vertices at the two ends of the strand of a loop: a morphism on the positive side and
the dual of a morphism on the other side. -/

theorem exists_loop_vertices {Z : C} : ∀ (b : Bool) (g : 𝟙_ C ⟶ signed b Z), g ≠ 0 →
    ∃ (s : 𝟙_ C ⟶ Z) (q : ∀ b : Bool, 𝟙_ C ⟶ mixed b (𝟙_ C) Z),
      (∀ b, q b ≫ toSource b s = (signedUnitIso b).inv) ∧ q b ≫ toTarget b s = g := by
  have hmate : ∀ (s : 𝟙_ C ⟶ Z) (p : Z ⟶ 𝟙_ C), s ≫ p = 𝟙 (𝟙_ C) →
      ((unitDualIso C).inv ≫ (show unitDual C ⟶ (Zᘁ : C) from toSource false p)) ≫
        (show (Zᘁ : C) ⟶ unitDual C from toSource false s) = (unitDualIso C).inv := by
    intro s p hsp
    have : (show unitDual C ⟶ (Zᘁ : C) from toSource false p) ≫
        (show (Zᘁ : C) ⟶ unitDual C from toSource false s) =
          @rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C) (RightRigidCategory.rightDual _)
            (RightRigidCategory.rightDual _) (s ≫ p) :=
      (@comp_rightAdjointMate C _ _ (𝟙_ C) Z (𝟙_ C) (RightRigidCategory.rightDual _) _
        (RightRigidCategory.rightDual _) s p).symm
    rw [hsp] at this
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (this.trans
      (@rightAdjointMate_id C _ _ (𝟙_ C) (RightRigidCategory.rightDual _)))).trans
        (Category.comp_id _))
  intro b g hg
  cases b with
  | true =>
    obtain ⟨p, hp⟩ := exists_comp_eq_id_of_unit_hom_ne_zero k (X := Z) (η := g) hg
    refine ⟨g, fun b => Bool.rec (motive := fun b => 𝟙_ C ⟶ mixed b (𝟙_ C) Z)
      ((unitDualIso C).inv ≫ (show unitDual C ⟶ (Zᘁ : C) from toSource false p)) (𝟙 _) b,
      fun b => ?_, Category.id_comp g⟩
    cases b
    · exact hmate g p hp
    · exact Category.id_comp _
  | false =>
    obtain ⟨s, p, hsp, hg'⟩ := exists_section_of_ne_zero_dual k (Z := Z) (g := g) hg
    refine ⟨s, fun b => Bool.rec (motive := fun b => 𝟙_ C ⟶ mixed b (𝟙_ C) Z)
      ((unitDualIso C).inv ≫ (show unitDual C ⟶ (Zᘁ : C) from toSource false p)) (𝟙 _) b,
      fun b => ?_, (Category.comp_id _).trans hg'.symm⟩
    cases b
    · exact hmate s p hsp
    · exact Category.id_comp _

end Leg

section Net

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- A morphism as the vertex of a list of one leg. -/
theorem exists_eq_single {ι : Type*} {A : ι → C} {L : List ι} {x : ι} (h : L = [x])
    (v : 𝟙_ C ⟶ listObj A L) :
    ∃ g : 𝟙_ C ⟶ A x, v = g ≫ (ρ_ (A x)).inv ≫ eqToHom (congrArg (listObj A) h.symm) := by
  subst h
  exact ⟨v ≫ (ρ_ (A x)).hom, by simp⟩

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The vertex of one leg followed by morphisms on the legs. -/
theorem single_comp_listMap {ι : Type*} {A B : ι → C} (G : ∀ i, A i ⟶ B i) {L : List ι} {x : ι}
    (h : L = [x]) (g : 𝟙_ C ⟶ A x) :
    (g ≫ (ρ_ (A x)).inv ≫ eqToHom (congrArg (listObj A) h.symm)) ≫ listMap G L =
      (g ≫ G x) ≫ (ρ_ (B x)).inv ≫ eqToHom (congrArg (listObj B) h.symm) := by
  subst h
  change (g ≫ (ρ_ (A x)).inv ≫ 𝟙 _) ≫ (G x ⊗ₘ 𝟙 (𝟙_ C)) =
    (g ≫ G x) ≫ (ρ_ (B x)).inv ≫ 𝟙 _
  simp

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- A trivial vertex of one leg. -/
theorem unitWordIso_single {ι : Type t} (s : ι → Bool) {L : List ι} {x : ι} (h : L = [x]) :
    (unitWordIso (C := C) s L).inv = (signedUnitIso (s x)).inv ≫
      (ρ_ (signed (s x) (𝟙_ C))).inv ≫
        eqToHom (congrArg (listObj fun d => signed (s d) (𝟙_ C)) h.symm) := by
  subst h
  change (λ_ (𝟙_ C)).inv ≫ ((signedUnitIso (s x)).inv ⊗ₘ 𝟙 (𝟙_ C)) =
    (signedUnitIso (s x)).inv ≫ (ρ_ (signed (s x) (𝟙_ C))).inv ≫ 𝟙 _
  rw [Category.comp_id, unitors_inv_equal, tensorHom_id, rightUnitor_inv_naturality]

omit [IsSpherical C] in
/-- A map with two 2-cells, one edge between them and no other has a nonzero value on a
suitable graph with any given nonzero vertex. -/
theorem exists_sphereValue_ne_zero_of_loop {D V E F : Type t} [Finite D]
    {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D} (d : D)
    (hD : ∀ y, y = d ∨ y = M.flip d) (hfix : ∀ y, (M.rot⁻¹ * M.flip) y = y)
    (h : HasSphereValue k C M o base) (X : E → C) (f : F)
    (v : 𝟙_ C ⟶ boundaryWord M o base X f) (hv : v ≠ 0) :
    ∃ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f,
      ψ f = v ∧ sphereValue h (extendedMk k M o base (fun _ => none) X ψ) ≠ 0 := by
  classical
  have hw : ∀ y, walk M y = [y] := fun y =>
    walk_eq_iterate M one_pos (hfix y) fun m hm hm' => absurd hm' (by omega)
  obtain ⟨Z, rfl⟩ : ∃ Z, X = fun _ => Z := by
    refine ⟨X (M.edge d), funext fun e => ?_⟩
    obtain ⟨y, rfl⟩ := M.edge_surjective e
    rcases hD y with rfl | rfl
    · rfl
    · rw [M.edge_flip_eq]
  obtain ⟨g, rfl⟩ := exists_eq_single (A := leg M o fun _ => Z) (hw (base f)) v
  have hg : g ≠ 0 := fun h0 => hv (by rw [h0, Limits.zero_comp])
  obtain ⟨s, q, hq, hqg⟩ := exists_loop_vertices k (o.1 (base f)) g hg
  set φ : ∀ f' : F, 𝟙_ C ⟶ listObj (fun y => mixed (o.1 y) (𝟙_ C) Z) (walk M (base f')) :=
    fun f' => q (o.1 (base f')) ≫ (ρ_ _).inv ≫
      eqToHom (congrArg (listObj fun y => mixed (o.1 y) (𝟙_ C) Z) (hw (base f')).symm)
  refine ⟨fun f' => φ f' ≫ listMap (fun y => toTarget (o.1 y) s) (walk M (base f')), ?_, ?_⟩
  · exact (single_comp_listMap (fun y => toTarget (o.1 y) s) (hw (base f)) _).trans
      (congrArg (· ≫ _) hqg)
  · have hslide := extendedMk_slide (k := k) (M := M) (o := o) (base := base)
      (Y := fun _ => none) (X := fun _ => 𝟙_ C) (X' := fun _ => Z) (fun _ => s) φ
    refine ne_of_eq_of_ne (congrArg (sphereValue h) hslide.symm) ?_
    have hplain : (fun f' => φ f' ≫ listMap (fun y => toSource (o.1 y) s) (walk M (base f'))) =
        fun f' => (unitWordIso (C := C) o.1 (walk M (base f'))).inv := by
      funext f'
      exact (single_comp_listMap (fun y => toSource (o.1 y) s) (hw (base f')) _).trans
        ((congrArg (· ≫ _) (hq _)).trans (unitWordIso_single o.1 (hw (base f'))).symm)
    exact ne_of_eq_of_ne ((congrArg (fun ψ => sphereValue h
      (extendedMk k M o base (fun _ => none) (fun _ => 𝟙_ C) ψ)) hplain).trans
        (sphereValue_plainNet h)) one_ne_zero

variable (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)

include hdim

/-- **On a map with two 2-cells, all edges between them and all vertices of valency two, a
nonzero vertex has a partner with a nonzero value.** -/
theorem exists_sphereValue_ne_zero_of_rot_rot {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D)
    (hbase : ∀ f, M.face (base f) = f) (htwo : Nat.card F = 2)
    (hrot : ∀ y, M.rot (M.rot y) = y) (hside : ∀ y, M.face y ≠ M.face (M.flip y))
    (h : HasSphereValue k C M o base) (X : E → C) (f : F)
    (v : 𝟙_ C ⟶ boundaryWord M o base X f) (hv : v ≠ 0) :
    ∃ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f,
      ψ f = v ∧ sphereValue h (extendedMk k M o base (fun _ => none) X ψ) ≠ 0 := by
  suffices key : ∀ (n : ℕ) {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
      (o : Orientation M) (base : F → D), Nat.card E = n → (∀ f, M.face (base f) = f) →
      Nat.card F = 2 → (∀ y, M.rot (M.rot y) = y) → (∀ y, M.face y ≠ M.face (M.flip y)) →
      ∀ (h : HasSphereValue k C M o base) (X : E → C) (f : F)
        (v : 𝟙_ C ⟶ boundaryWord M o base X f), v ≠ 0 →
        ∃ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f,
          ψ f = v ∧ sphereValue h (extendedMk k M o base (fun _ => none) X ψ) ≠ 0 from
    key _ M o base rfl hbase htwo hrot hside h X f v hv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D V E F _ M o base hn hbase htwo hrot hside h X f v hv
  have hrne : ∀ y, M.rot y ≠ y := fun y e => hside y (by
    rw [M.face_flip_eq, show M.rot.symm y = y from by rw [Equiv.symm_apply_eq, e]])
  by_cases hloop : ∃ d, M.rot d = M.flip d
  · obtain ⟨d, hd⟩ := hloop
    have hd' : M.rot (M.flip d) = d := by rw [← hd, hrot]
    have hfd : (M.rot⁻¹ * M.flip) d = d := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hd]
    have hffd : (M.rot⁻¹ * M.flip) (M.flip d) = M.flip d := by
      rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hd']
    have : Finite F := Finite.of_surjective _ M.face_surjective
    obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 htwo
    have hface : ∀ g, g = M.face d ∨ g = M.face (M.flip d) := by
      intro g
      have hm : ∀ x, x = a ∨ x = b := fun x => by
        have : x ∈ ({a, b} : Set F) := by rw [hab]; trivial
        simpa using this
      rcases hm g with rfl | rfl <;> rcases hm (M.face d) with h1 | h1 <;>
        rcases hm (M.face (M.flip d)) with h2 | h2 <;>
        first
          | exact Or.inl h1.symm
          | exact Or.inr h2.symm
          | exact absurd (h1.trans h2.symm) (hside d)
    have hD : ∀ y, y = d ∨ y = M.flip d := fun y => by
      rcases hface (M.face y) with e | e
      · exact Or.inl (((M.face_eq_iff _ _).1 e.symm).eq_of_left hfd).symm
      · exact Or.inr (((M.face_eq_iff _ _).1 e.symm).eq_of_left hffd).symm
    exact exists_sphereValue_ne_zero_of_loop d hD
      (fun y => (hD y).elim (fun e => by rw [e, hfd]) fun e => by rw [e, hffd]) h X f v hv
  push Not at hloop
  obtain ⟨d, -⟩ := M.face_surjective f
  obtain ⟨D', V', E', F', _, M', ι, he⟩ := M.exists_isVertexErasure (hrot d) (hrne d) (hloop d)
  obtain ⟨⟨o'⟩, ⟨base'', hbase''⟩⟩ := nonempty_orientation_and_firstSides M'
  set o₁ := liftOrientation he o'
  set base₁ := liftBase he hbase''
  have hb : ∀ g, M.face (base g) = M.face (base₁ g) := fun g =>
    (hbase g).trans (face_liftBase he hbase'' g).symm
  have h₀ : HasSphereValue k C M o₁ base :=
    (hasSphereValue_choices_iff k o₁ fun g => rfl).1 h
  have h₁ : HasSphereValue k C M o₁ base₁ := (hasSphereValue_choices_iff k o₁ hb).1 h₀
  have ho := liftOrientation_apply he o'
  have hbo := liftBase_face he hbase''
  have h' : HasSphereValue k C M' o' base'' :=
    (hasSphereValue_eraseVertex_iff he ho hbo hbase'' hdim IsFusion.unit_end).1 h₁
  have hpush₀ : ∀ x, sphereValue h₀ (extendedReorient k M o o₁ base (fun _ => none) x) =
      sphereValue h x :=
    LinearMap.congr_fun (sphereValue_comp_of_transfer h h₀
      (τ := (extendedReorient k M o o₁ base fun _ => none).toLinearMap)
      (extendedReorient_plainNet k o o₁ base) fun ψ' hψ' p Z => by
        rw [LinearMap.comp_assoc, extendedReorient_comp_extendedLoops, ← LinearMap.comp_assoc,
          hψ' p Z, LinearMap.smul_comp])
  have hpush₁ : ∀ x, sphereValue h₁ (extendedRebase k o₁ hb (fun _ hn => absurd rfl hn) x) =
      sphereValue h₀ x :=
    LinearMap.congr_fun (sphereValue_comp_of_transfer h₀ h₁
      (τ := (extendedRebase k o₁ hb (Y := fun _ => none) fun _ hn => absurd rfl hn).toLinearMap)
      (extendedRebase_plainNet k hb) fun ψ' hψ' p Z => by
        rw [LinearMap.comp_assoc, TuraevViro.Excision.extendedRebase_comp_loops,
          ← LinearMap.comp_assoc, hψ' p Z, LinearMap.smul_comp])
  have hpush' : ∀ x, sphereValue h' (extendedEraseVertexNet k (Y := fun _ => none)
      (Y' := fun _ => none) he ho hbo hbase'' (fun _ => rfl) x) = sphereValue h₁ x :=
    LinearMap.congr_fun (sphereValue_comp_extendedEraseVertexNet he ho hbo hbase''
      IsFusion.unit_end h₁ h')
  -- the three steps on the vertices are bijections
  set X' := eraseVertexColour M ι d o' (reverseColour M o o₁ X)
  have hT : ∀ g, ∃ T : (𝟙_ C ⟶ boundaryWord M o base X g) ≃
      (𝟙_ C ⟶ boundaryWord M o₁ base₁ (reverseColour M o o₁ X) g),
      ∀ a, T a = turnWalk M (leg M o₁ (reverseColour M o o₁ X)) (hb g)
        (a ≫ listMap (fun y => (reverseLegIso M o o₁ X y).hom) (walk M (base g))) := fun g => by
    have : IsIso (listMap (fun y => (reverseLegIso M o o₁ X y).hom) (walk M (base g))) :=
      isIso_listMap _ (fun _ => inferInstance) _
    exact ⟨((Iso.homToEquiv (asIso (listMap (fun y => (reverseLegIso M o o₁ X y).hom)
      (walk M (base g))))).trans (turnWalk M _ (hb g))), fun a => rfl⟩
  choose T hT using hT
  obtain ⟨g₀, rfl⟩ := (firstSideFace he hbase'').surjective f
  set v' : 𝟙_ C ⟶ boundaryWord M' o' base'' X' g₀ :=
    T _ v ≫ (wordIso he ho hbo (reverseColour M o o₁ X) g₀).hom
  have hT0 : ∀ g, T g 0 = 0 := fun g => by
    rw [hT, Limits.zero_comp]
    exact map_zero (turnWalkLinear k _ (hb g))
  have hv' : v' ≠ 0 := fun h0 => hv <| (T _).injective <| by
    rw [hT0]
    exact ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (wordIso he ho hbo (reverseColour M o o₁ X) g₀).hom_inv_id.symm).trans
        (Category.assoc _ _ _).symm)).trans ((congrArg (· ≫ _) h0).trans Limits.zero_comp)
  have hlt : Nat.card E' < n := by
    rw [← hn, ← he.card_edge]
    exact Nat.lt_succ_self _
  have hside' : ∀ x, M'.face x ≠ M'.face (M'.flip x) := by
    intro x hx
    have hx' := (he.face_eq_iff _ _).1 hx
    by_cases h1 : ι x = M.flip d
    · rw [he.flip_apply_flip x h1, h1, M.face_flip_eq (M.rot d), M.rot.symm_apply_apply] at hx'
      exact hside d hx'.symm
    by_cases h2 : ι x = M.flip (M.rot d)
    · rw [he.flip_apply_flip_rot x h2, h2, M.face_flip_eq (M.rot d), M.rot.symm_apply_apply]
        at hx'
      exact hside d hx'
    rw [he.flip_apply x h1 h2] at hx'
    exact hside _ hx'
  obtain ⟨φ, hφ, hφne⟩ := ih _ hlt M' o' base'' rfl hbase'' (he.card_face.trans htwo)
    (fun x => he.injective (by rw [he.rot_apply, he.rot_apply, hrot])) hside' h' X' g₀ v' hv'
  let χ := extendVertices he hbase'' (Y := fun _ => none) (Y' := fun _ => none) (fun _ => rfl)
    fun g => φ g ≫ (wordIso he ho hbo (reverseColour M o o₁ X) g).inv
  refine ⟨fun g => (T g).symm (χ g), ?_, ?_⟩
  · refine (T _).symm_apply_eq.2 ?_
    refine (extendVertices_apply he hbase'' (Y := fun _ => none) (Y' := fun _ => none)
      (fun _ => rfl) _ g₀).trans ((Category.id_comp _).trans ?_)
    exact (congrArg (· ≫ (wordIso he ho hbo (reverseColour M o o₁ X) g₀).inv) hφ).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (wordIso he ho hbo (reverseColour M o o₁ X) g₀).hom_inv_id).trans (Category.comp_id _)))
  · set T' : ∀ g, 𝟙_ C ⟶ boundaryWord M o₁ base₁ (reverseColour M o o₁ X) g :=
      fun g => T g ((T g).symm (χ g))
    have hχ' : T' = χ := funext fun g => (T g).apply_symm_apply (χ g)
    have hvert : (fun g => restrictVertices (Y := fun _ => none) (Y' := fun _ => none)
        (fun _ => rfl) T' g ≫ (wordIso he ho hbo (reverseColour M o o₁ X) g).hom) = φ :=
      funext fun g => (congrArg (fun ψ => restrictVertices (Y := fun _ => none)
        (Y' := fun _ => none) (fun _ => rfl) ψ g ≫ _) hχ').trans
        ((congrArg (· ≫ _) (congrFun (restrictVertices_extendVertices he hbase''
          (Y := fun _ => none) (Y' := fun _ => none) (fun _ => rfl) _) g)).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              (wordIso he ho hbo (reverseColour M o o₁ X) g).inv_hom_id).trans
                (Category.comp_id _))))
    refine ne_of_eq_of_ne ?_ hφne
    refine (hpush₀ _).symm.trans ((congrArg (sphereValue h₀)
      (extendedReorient_mk k M o o₁ base _ X _)).trans ?_)
    refine (hpush₁ _).symm.trans ((congrArg (sphereValue h₁)
      (extendedRebase_mk k o₁ hb _ _ _)).trans ?_)
    refine (congrArg (fun ψ => sphereValue h₁ (extendedMk k M o₁ base₁ (fun _ => none)
      (reverseColour M o o₁ X) ψ)) (funext fun g => (hT g ((T g).symm (χ g))).symm)).trans ?_
    refine (hpush' _).symm.trans ((congrArg (sphereValue h')
      (extendedEraseVertexNet_mk k he ho hbo hbase'' _ _ _)).trans ?_)
    exact congrArg (fun ψ => sphereValue h' (extendedMk k M' o' base'' (fun _ => none) X' ψ)) hvert

/-- **The pairing of the two 2-cells of a cycle on the sphere is nondegenerate.**  On a
connected map of Euler characteristic two with two 2-cells and every edge between them, a
vertex whose graphs all have value zero is zero. -/
theorem eq_zero_of_sphereValue_mk_eq_zero {D V E F : Type t} [Finite D]
    {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}
    (hbase : ∀ f, M.face (base f) = f) (d : D) (hconn : ∀ d', M.component d' = M.component d)
    (hχ : M.componentEulerChar (M.component d) = 2) {f₀ f₁ : F} (hne : f₀ ≠ f₁)
    (htwo : ∀ f, f = f₀ ∨ f = f₁) (hside : ∀ y, M.face y ≠ M.face (M.flip y))
    (h : HasSphereValue k C M o base) (X : E → C) {v : 𝟙_ C ⟶ boundaryWord M o base X f₀}
    (hzero : ∀ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f, ψ f₀ = v →
      sphereValue h (extendedMk k M o base (fun _ => none) X ψ) = 0) : v = 0 := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have := Fintype.ofFinite D
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  have hF : Nat.card F = 2 := Nat.card_eq_two_iff.2 ⟨f₀, f₁, hne, Set.eq_univ_of_forall
    fun f => by simpa using htwo f⟩
  have huniv : {y | M.component y = M.component d} = Set.univ := Set.eq_univ_of_forall hconn
  have hVE : Fintype.card V = Fintype.card E := by
    rw [componentEulerChar, huniv, Set.image_univ, Set.image_univ, Set.image_univ,
      M.vert_surjective.range_eq, M.edge_surjective.range_eq, M.face_surjective.range_eq,
      Set.ncard_univ, Set.ncard_univ, Set.ncard_univ, hF, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hχ
    omega
  have hrne : ∀ y, M.rot y ≠ y := fun y e => hside y (by
    rw [M.face_flip_eq, show M.rot.symm y = y from by rw [Equiv.symm_apply_eq, e]])
  have hfibE : ∀ e, (Finset.univ.filter fun y => M.edge y = e).card = 2 := by
    intro e
    obtain ⟨a, rfl⟩ := M.edge_surjective e
    rw [show (Finset.univ.filter fun y => M.edge y = M.edge a) = {a, M.flip a} from
      Finset.ext fun y => by
        rw [Finset.mem_filter, eq_comm (a := M.edge y), M.edge_eq_iff]
        simp,
      Finset.card_pair (M.flip_ne a).symm]
  have hcard : ∑ p : V, (Finset.univ.filter fun y => M.vert y = p).card = ∑ _p : V, 2 := by
    rw [← Finset.card_eq_sum_card_fiberwise fun y _ => Finset.mem_univ (M.vert y),
      Finset.card_eq_sum_card_fiberwise fun y _ => Finset.mem_univ (M.edge y),
      Finset.sum_congr rfl fun e _ => hfibE e, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Finset.card_univ, hVE]
  have hle : ∀ p ∈ (Finset.univ : Finset V),
      2 ≤ (Finset.univ.filter fun y => M.vert y = p).card := by
    intro p _
    obtain ⟨a, rfl⟩ := M.vert_surjective p
    rw [← Finset.card_pair (hrne a).symm]
    exact Finset.card_le_card fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · simp
      · rw [Finset.mem_singleton] at hy
        simp [hy, M.vert_rot_eq]
  have hrot : ∀ y, M.rot (M.rot y) = y := by
    intro y
    by_contra hy
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hcard.symm (M.vert y) (Finset.mem_univ _)
    have hsub : ({y, M.rot y, M.rot (M.rot y)} : Finset D) ⊆
        Finset.univ.filter fun z => M.vert z = M.vert y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [M.vert_rot_eq]
    have h3 : ({y, M.rot y, M.rot (M.rot y)} : Finset D).card = 3 :=
      Finset.card_eq_three.2
        ⟨_, _, _, (hrne y).symm, Ne.symm hy, (hrne _).symm, rfl⟩
    have := Finset.card_le_card hsub
    omega
  by_contra hv
  obtain ⟨ψ, hψ, hψne⟩ :=
    exists_sphereValue_ne_zero_of_rot_rot hdim M o base hbase hF hrot hside h X f₀ v hv
  exact hψne (hzero ψ hψ)

end Net

end ShortProofs.TuraevViroExtended
