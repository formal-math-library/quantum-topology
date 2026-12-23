/-
Moves away from two discs commute with the insertion of a tube on coloured graphs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.SwapTube
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorErasure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNet
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNetMoves
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelTube

/-!
# The tube and the moves on coloured graphs

The insertion of a tube between two discs carries fixed graphs to fixed graphs and commutes with
renamings and with other first sides of the other 2-cells.

## Main results

* `tubeNet_mem_fixedNets`: fixed graphs go to fixed graphs.
* `relabelNet_tubeNet`: renamings.
* `tubeNet_extendedRebase`: other first sides.
* `tubeVertices_congr`: the vertex of the tube depends only on the legs and vertices of the
  two discs.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours tubeVertex_congr)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {f g : F} {f' g' : F'}

/-- The vertex colour read at an equal colour and an equal word. -/
theorem stateVertex_eqToHom {y y' : Option (DrinfeldCenter C)} (hy : y = y') {W W' : C}
    (hW : W = W') (φ : discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C)) ⟶ W)
    (p : discSource (y'.map fun Z => (ᘁZ : DrinfeldCenter C)) =
      discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C))) :
    stateVertex k y' (eqToHom p ≫ φ ≫ eqToHom hW) =
      stateVertex k y φ ≫ eqToHom (congrArg₂ discWord hy hW) := by
  subst hy hW
  simp

omit [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C]
  [MonoidalCategory C] in
/-- A member of a family between casts read at an equal index. -/
theorem exists_eqToHom_congr {ι : Type*} {S T : ι → C} (Φ : ∀ i, S i ⟶ T i) {i j : ι} (e : i = j)
    {A B : C} (p : A = S i) (q : T i = B) :
    ∃ p' q', eqToHom p ≫ Φ i ≫ eqToHom q = eqToHom p' ≫ Φ j ≫ eqToHom q' := by
  subst e
  exact ⟨p, q, rfl⟩

omit [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C]
  [MonoidalCategory C] in
/-- A morphism between two layers of casts. -/
theorem eqToHom_layers {A B S S₁ T₀ T W U W' : C} (φ : A ⟶ B) (a : S = S₁) (a' : S₁ = A)
    (b : B = W) (c : W = T₀) (d : T₀ = T) (a₁ : S = U) (a₂ : U = A) (b₁ : B = W') (c₁ : W' = T) :
    (eqToHom a ≫ (eqToHom a' ≫ φ ≫ eqToHom b) ≫ eqToHom c) ≫ eqToHom d =
      eqToHom a₁ ≫ (eqToHom a₂ ≫ φ ≫ eqToHom b₁) ≫ eqToHom c₁ := by
  subst a a' b c d b₁ a₁
  simp

omit [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C]
  [MonoidalCategory C] in
/-- Casts around a morphism in two layers are one layer. -/
theorem eqToHom_flatten {A B S S₁ T₀ T W : C} (φ : A ⟶ B) (a : S = S₁) (a' : S₁ = A)
    (b : B = W) (c : W = T₀) (d : T₀ = T) (a₁ : S = A) (b₁ : B = T) :
    (eqToHom a ≫ (eqToHom a' ≫ φ ≫ eqToHom b) ≫ eqToHom c) ≫ eqToHom d =
      eqToHom a₁ ≫ φ ≫ eqToHom b₁ := by
  subst a a' b c d
  simp

variable (o : Orientation M) (o' : Orientation M') (h : f ≠ g) (h' : f' ≠ g')
  (Y : F → Option (Center C)) (Y' : F' → Option (Center C)) {z₁ z₂ : Center C}
  (hf : Y f = some z₁) (hg : Y g = some z₂) (hf' : Y' f' = some z₁) (hg' : Y' g' = some z₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

/-- **The vertex of the tube depends only on the legs and the vertices of the two discs.** -/
theorem tubeVertices_congr (X : E ⊕ PUnit.{t + 1} → C) (X' : E' ⊕ PUnit.{t + 1} → C)
    (hlf : (walk M (base.1 f)).map (leg M o fun e => X (Sum.inl e)) =
      (walk M' (base'.1 f')).map (leg M' o' fun e => X' (Sum.inl e)))
    (hlg : (walk M (base.1 g)).map (leg M o fun e => X (Sum.inl e)) =
      (walk M' (base'.1 g')).map (leg M' o' fun e => X' (Sum.inl e)))
    (hX : X (Sum.inr PUnit.unit) = X' (Sum.inr PUnit.unit))
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)
    (φ' : ∀ a, discSource (leftDualColours Y' a) ⟶
      boundaryWord M' o' base'.1 (fun e => X' (Sum.inl e)) a)
    (hφf : ∃ p q, φ' f' = eqToHom p ≫ φ f ≫ eqToHom q)
    (hφg : ∃ p q, φ' g' = eqToHom p ≫ φ g ≫ eqToHom q) :
    ∃ p q, tubeVertices o' h' Y' k hf' hg' π X' φ' ⟨f', h'⟩ =
      eqToHom p ≫ tubeVertices o h Y k hf hg π X φ ⟨f, h⟩ ≫ eqToHom q := by
  obtain ⟨pf, qf, hφf⟩ := hφf
  obtain ⟨pg, qg, hφg⟩ := hφg
  obtain ⟨e, he⟩ := tubeVertex_congr o h o' h' Y Y' X X' hlf hlg hX hf hg hf' hg' π
    (stateVertex k (Y f) (φ f)) (stateVertex k (Y g) (φ g))
    (stateVertex k (Y' f') (φ' f')) (stateVertex k (Y' g') (φ' g'))
    ⟨_, by rw [hφf]; exact stateVertex_eqToHom k (hf.trans hf'.symm) qf (φ f) pf⟩
    ⟨_, by rw [hφg]; exact stateVertex_eqToHom k (hg.trans hg'.symm) qg (φ g) pg⟩
  refine ⟨(discSource_tubeColours h' Y' rfl).trans (discSource_tubeColours h Y rfl).symm,
    TuraevViro.Excision.tubeWord_congr o h o' h' X X' hlf hlg hX, ?_⟩
  simp only [tubeVertices, dif_pos, he, Category.assoc, eqToHom_trans_assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm))

/-- A vertex away from the tube is the old one. -/
theorem tubeVertices_of_ne (X : E ⊕ PUnit.{t + 1} → C)
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)
    {a : {a : F // a ≠ g}} (ha : a ≠ ⟨f, h⟩) :
    tubeVertices o h Y k hf hg π X φ a = eqToHom (discSource_tubeColours_of_ne h Y ha) ≫
      φ a.1 ≫ eqToHom (boundaryWord_tubeMap_of_ne o h ha X) :=
  dif_neg ha

omit [RigidCategory C] [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The sides of the decomposition with the tube from a side of another 2-cell. -/
theorem walk_tubeMap_inl {x : D} (hxf : M.face x ≠ f) (hxg : M.face x ≠ g) :
    walk (tubeMap M base h) (Sum.inl x) = (walk M x).map Sum.inl := by
  have hit := iterate_tubeStep_of_ne M base h hxf hxg
  have hp : Function.minimalPeriod (⇑((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip))
      (Sum.inl x) = Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) x := by
    rw [tubeMap_step]
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt, hit]
    exact Sum.inl_injective.eq_iff
  dsimp only [walk]
  rw [hp, tubeMap_step]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_iterate, List.getElem_map]
  exact hit i

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Turning a vertex along a map of darts that keeps the sides. -/
theorem discTurn_map {P : D → C} {P' : D' → C} {ι : D → D'} (hP : ∀ d, P d = P' (ι d))
    {a a' : D} (hF : M.face a = M.face a') (hF' : M'.face (ι a) = M'.face (ι a'))
    (h₁ : (walk M a).map ι = walk M' (ι a)) (h₂ : (walk M a').map ι = walk M' (ι a'))
    {y y' : Option (Center C)} (hy : y = y') (hya : y ≠ none → a = a')
    (hya' : y' ≠ none → ι a = ι a') (s : discSource y' = discSource y)
    (ψ : discSource y ⟶ listObj P (walk M a)) :
    discTurn M' P' hF' y' hya' (eqToHom s ≫ ψ ≫ eqToHom (listObj_eq_of_map hP h₁)) =
      eqToHom s ≫ discTurn M P hF y hya ψ ≫ eqToHom (listObj_eq_of_map hP h₂) := by
  subst hy
  simp only [eqToHom_refl, Category.id_comp]
  cases y with
  | none => exact turnWalk_map hP hF hF' h₁ h₂ ψ
  | some y =>
    obtain rfl := hya (Option.some_ne_none y)
    show (ψ ≫ eqToHom _) ≫ eqToHom _ = (ψ ≫ eqToHom _) ≫ eqToHom _
    simp

section Moves

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **A tube carries fixed graphs to fixed graphs.** -/
theorem tubeNet_mem_fixedNets
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {x : extendedSpace k C M o base.1 (leftDualColours Y)}
    (hx : x ∈ fixedNets k M o base.1 (leftDualColours Y)) :
    tubeNet o h Y k hf hg π r x ∈ fixedNets k (tubeMap M base h) (tubeOrientation base o h)
      (tubeBase M base h).1 (leftDualColours (tubeColours f g Y)) := by
  rw [← map_range_cylinder_stateNetEquiv k M o base Y r hdim] at hx
  obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hx
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  rw [tubeNet, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact stateNetEquiv_mem_fixedNets k (tubeMap M base h) (tubeOrientation base o h)
    (tubeBase M base h) (tubeColours f g Y) r hdim
    ⟨tubeInsertion k o h Y hf hg π r.1 u,
      LinearMap.congr_fun (cylinderOperator_comp_tubeInsertion k o h Y hf hg π r) u⟩

omit [IsSpherical C] in
/-- **Renaming commutes with the insertion of a tube.** -/
theorem relabelNet_tubeNet (R : CellRelabel M M') (hbf : R.dart (base.1 f) = base'.1 f')
    (hbg : R.dart (base.1 g) = base'.1 g')
    (ho : ∀ d, o.1 d = o'.1 (R.dart d)) (hb : ∀ a, R.dart (base.1 a) = base'.1 (R.face a))
    (hY₀ : ∀ a, leftDualColours Y a = leftDualColours Y' (R.face a))
    (hYt : ∀ a, leftDualColours (tubeColours f g Y) a =
      leftDualColours (tubeColours f' g' Y') ((R.tube h h' hbf hbg).face a))
    (hot : ∀ z, (tubeOrientation base o h).1 z =
      (tubeOrientation base' o' h').1 ((R.tube h h' hbf hbg).dart z))
    (hbt : ∀ a, (R.tube h h' hbf hbg).dart ((tubeBase M base h).1 a) =
      (tubeBase M' base' h').1 ((R.tube h h' hbf hbg).face a))
    (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    relabelNet (R.tube h h' hbf hbg) hYt hot hbt k (tubeNet o h Y k hf hg π r x) =
      tubeNet o' h' Y' k hf' hg' π r (relabelNet R hY₀ ho hb k x) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  obtain rfl := R.face_eq_of_dart hbf
  obtain rfl := R.face_eq_of_dart hbg
  suffices key : relabelNet (R.tube h h' hbf hbg) hYt hot hbt k ∘ₗ tubeNet o h Y k hf hg π r =
      tubeNet o' h' Y' k hf' hg' π r ∘ₗ relabelNet R hY₀ ho hb k from LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, tubeNet_mk, map_sum, map_smul]
  refine Eq.trans ?_ ((congrArg (tubeNet o' h' Y' k hf' hg' π r)
    (relabelNet_mk R hY₀ ho hb k X ψ)).trans (tubeNet_mk o' h' Y' k hf' hg' π r _ _)).symm
  refine Finset.sum_congr rfl fun κ _ => congrArg (r.1 κ ^ 2 • ·) ?_
  refine (relabelNet_mk (R.tube h h' hbf hbg) hYt hot hbt k _ _).trans ?_
  refine extendedMk_eq_extendedMk_of_eqToHom k _
    (funext fun e => by rcases e with e | e <;> rfl) _ _ fun a q => ?_
  have hleg : ∀ d, leg M o X d = leg M' o' (fun e => X (R.edge.symm e)) (R.dart d) := fun d => by
    simp only [leg, ho, ← R.map_edge, Equiv.symm_apply_apply]
  have hwalk : ∀ c, (walk M (base.1 c)).map (leg M o X) =
      (walk M' (base'.1 (R.face c))).map (leg M' o' fun e => X (R.edge.symm e)) := fun c => by
    rw [← hb, ← map_walk_equiv R.map_rot R.map_flip, List.map_map]
    exact List.map_congr_left fun d _ => hleg d
  have hv : ∀ c, ∃ p q, relabelVertices R hY₀ ho hb X ψ (R.face c) =
      eqToHom p ≫ ψ c ≫ eqToHom q := fun c =>
    exists_eqToHom_congr ψ (R.face.symm_apply_apply c) _ _
  obtain ⟨c, rfl⟩ := (R.tube h h' hbf hbg).face.surjective a
  simp only [relabelVertices]
  obtain ⟨p₀, q₀, e₀⟩ := exists_eqToHom_congr (tubeVertices o h Y k hf hg π
    (Sum.elim X fun _ => κ.out) ψ) ((R.tube h h' hbf hbg).face.symm_apply_apply c) _ _
  refine (congrArg (· ≫ eqToHom q) e₀).trans ?_
  by_cases hc : c = ⟨f, h⟩
  · subst hc
    obtain ⟨p₁, q₁, e₁⟩ := tubeVertices_congr k o o' h h' Y Y' hf hg hf' hg' π
      (Sum.elim X fun _ => κ.out) (Sum.elim (fun e => X (R.edge.symm e)) fun _ => κ.out)
      (hwalk f) (hwalk g) rfl ψ _ (hv f) (hv g)
    refine Eq.trans ?_ ((vertex_congr (tubeVertices o' h' Y' k hf' hg' π _ _)
      (R.tube_face_left h h' hbf hbg)).trans
        (congrArg (fun u => eqToHom _ ≫ u ≫ eqToHom _) e₁)).symm
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · have hne : (R.tube h h' hbf hbg).face c ≠ ⟨R.face f, h'⟩ := fun e =>
      hc (((R.tube h h' hbf hbg).face.injective) (e.trans (R.tube_face_left h h' hbf hbg).symm))
    obtain ⟨p₁, q₁, e₁⟩ := hv c.1
    refine (congrArg (fun u => (eqToHom p₀ ≫ u ≫ eqToHom q₀) ≫ eqToHom q)
      (tubeVertices_of_ne k o h Y hf hg π (Sum.elim X fun _ => κ.out) ψ hc)).trans ?_
    refine Eq.trans ?_ ((tubeVertices_of_ne k o' h' Y' hf' hg' π _ _ hne).trans
      (congrArg (fun u => eqToHom _ ≫ u ≫ eqToHom _) e₁)).symm
    exact eqToHom_layers (ψ c.1) _ _ _ _ _ _ _ _ _

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The decompositions with the tube for two choices of first sides that agree at the two
discs. -/
theorem exists_cellRelabel_tube_rebase (base₂ : {b : F → D // ∀ f, M.face (b f) = f})
    (h₁ : base₂.1 f = base.1 f) (h₂ : base₂.1 g = base.1 g) :
    ∃ R : CellRelabel (tubeMap M base h) (tubeMap M base₂ h),
      (∀ z, R.dart z = z) ∧ ∀ a, R.face a = a := by
  let R₀ : CellRelabel M M :=
    { dart := Equiv.refl D
      vert := Equiv.refl V
      edge := Equiv.refl E
      face := Equiv.refl F
      map_rot := fun _ => rfl
      map_flip := fun _ => rfl
      map_vert := fun _ => rfl
      map_edge := fun _ => rfl
      map_face := fun _ => rfl }
  refine ⟨R₀.tube h h h₁.symm h₂.symm, ?_, fun a => rfl⟩
  rintro (z | z) <;> rfl

omit [IsSpherical C] in
/-- **Other first sides off the two discs commute with the insertion of a tube.** -/
theorem tubeNet_extendedRebase (base₂ : {b : F → D // ∀ f, M.face (b f) = f})
    (h₁ : base₂.1 f = base.1 f) (h₂ : base₂.1 g = base.1 g)
    (hB : ∀ a, M.face (base.1 a) = M.face (base₂.1 a))
    (hBY : ∀ a, leftDualColours Y a ≠ none → base.1 a = base₂.1 a)
    (R : CellRelabel (tubeMap M base h) (tubeMap M base₂ h)) (hd : ∀ z, R.dart z = z)
    (hT : ∀ a : {a : F // a ≠ g}, (tubeMap M base h).face ((tubeBase M base h).1 a) =
      (tubeMap M base h).face (Sum.inl (base₂.1 a.1)))
    (hTY : ∀ a, leftDualColours (tubeColours f g Y) a ≠ none →
      (tubeBase M base h).1 a = Sum.inl (base₂.1 a.1))
    (hZ : ∀ a, leftDualColours (tubeColours f g Y) a =
      leftDualColours (tubeColours f g Y) (R.face a))
    (hot : ∀ z, (tubeOrientation base o h).1 z = (tubeOrientation base₂ o h).1 (R.dart z))
    (hbt : ∀ a : {a : F // a ≠ g}, R.dart (Sum.inl (base₂.1 a.1)) =
      (tubeBase M base₂ h).1 (R.face a))
    (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    relabelNet R hZ hot hbt k
        (extendedRebase k (tubeOrientation base o h) hT hTY (tubeNet o h Y k hf hg π r x)) =
      tubeNet (base := base₂) o h Y k hf hg π r (extendedRebase k o hB hBY x) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hfc : ∀ a, R.face a = a := fun a => by
    obtain ⟨z, rfl⟩ := (tubeMap M base h).face_surjective a
    rw [R.map_face, hd]
    rfl
  let L := relabelNet R hZ hot hbt k ∘ₗ
    (extendedRebase k (tubeOrientation base o h) hT hTY).toLinearMap
  suffices key : L ∘ₗ tubeNet o h Y k hf hg π r =
      tubeNet (base := base₂) o h Y k hf hg π r ∘ₗ (extendedRebase k o hB hBY).toLinearMap from
    LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  refine (congrArg L (tubeNet_mk o h Y k hf hg π r X ψ)).trans ((map_sum L _ _).trans
    (Eq.trans ?_ ((congrArg (tubeNet (base := base₂) o h Y k hf hg π r)
      (extendedRebase_mk k o hB hBY X ψ)).trans
        (tubeNet_mk (base := base₂) o h Y k hf hg π r X _)).symm))
  refine Finset.sum_congr rfl fun κ _ =>
    (map_smul L (r.1 κ ^ 2) _).trans (congrArg (r.1 κ ^ 2 • ·) ?_)
  refine ((congrArg (relabelNet R hZ hot hbt k) (extendedRebase_mk k (tubeOrientation base o h) hT
    hTY (Sum.elim X fun _ => κ.out) (tubeVertices o h Y k hf hg π _ ψ))).trans
    (relabelNet_mk R hZ hot hbt k _ _)).trans ?_
  have hedge : ∀ e, R.edge.symm e = e := fun e => by
    obtain ⟨z, rfl⟩ := (tubeMap M base h).edge_surjective e
    rw [Equiv.symm_apply_eq, R.map_edge, hd]
    rfl
  refine extendedMk_eq_extendedMk_of_eqToHom k _ (funext fun e => by rw [hedge]) _ _ fun a q => ?_
  simp only [relabelVertices]
  obtain ⟨p₀, q₀, e₀⟩ := exists_eqToHom_congr (fun a => discTurn (tubeMap M base h) _ (hT a)
    (leftDualColours (tubeColours f g Y) a) (hTY a)
      (tubeVertices o h Y k hf hg π (Sum.elim X fun _ => κ.out) ψ a))
    (R.face.symm_apply_eq.2 (hfc a).symm) _ _
  refine (congrArg (· ≫ eqToHom q) e₀).trans ?_
  by_cases ha : a = ⟨f, h⟩
  · subst ha
    obtain ⟨p₁, q₁, e₁⟩ := tubeVertices_congr k o o h h Y Y hf hg hf hg π
      (base := base) (base' := base₂) (Sum.elim X fun _ => κ.out) (Sum.elim X fun _ => κ.out)
      (by rw [h₁]) (by rw [h₂]) rfl ψ
      (fun c => discTurn M (leg M o X) (hB c) (leftDualColours Y c) (hBY c) (ψ c))
      ⟨rfl, _, (discTurn_of_side_eq _ h₁.symm _ _ _ _).trans (Category.id_comp _).symm⟩
      ⟨rfl, _, (discTurn_of_side_eq _ h₂.symm _ _ _ _).trans (Category.id_comp _).symm⟩
    refine Eq.trans ?_ e₁.symm
    refine (congrArg (fun u => (eqToHom p₀ ≫ u ≫ eqToHom q₀) ≫ eqToHom q)
      (discTurn_of_side_eq _ (congrArg Sum.inl h₁.symm) _ _ _ _)).trans ?_
    simp only [Category.assoc, eqToHom_trans]
    exact congrArg (eqToHom p₀ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_trans _ _)))
  · have hc : a.1 ≠ f := fun e => ha (Subtype.ext e)
    have hy : leftDualColours Y a.1 = leftDualColours (tubeColours f g Y) a := by
      simp [leftDualColours, tubeColours, hc]
    refine Eq.trans ?_ (tubeVertices_of_ne k (base := base₂) o h Y hf hg π _ _ ha).symm
    refine (congrArg (fun u => (eqToHom p₀ ≫ u ≫ eqToHom q₀) ≫ eqToHom q)
      ((congrArg (discTurn _ _ _ _ _) (tubeVertices_of_ne k o h Y hf hg π
        (Sum.elim X fun _ => κ.out) ψ ha)).trans
      (discTurn_map (P := leg M o X) (P' := leg (tubeMap M base h) (tubeOrientation base o h)
          (Sum.elim X fun _ => κ.out)) (ι := Sum.inl) (fun _ => rfl) (hB a.1) (hT a)
        (walk_tubeMap_inl h (by rwa [base.2]) (by rw [base.2]; exact a.2)).symm
        (walk_tubeMap_inl h (by rwa [base₂.2]) (by rw [base₂.2]; exact a.2)).symm
        hy (hBY a.1) (hTY a) _ (ψ a.1)))).trans ?_
    exact eqToHom_flatten _ _ _ _ _ _ _ _

end Moves

end ShortProofs.TuraevViroExtended
