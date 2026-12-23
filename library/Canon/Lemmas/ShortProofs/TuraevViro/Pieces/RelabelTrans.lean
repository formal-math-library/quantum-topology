/-
Two isomorphisms of cell decompositions in a row.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandRelabelling
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSteps
import Canon.Lemmas.StringNet.ReorientRebase

/-!
# Composites of relabellings

The isomorphism of the states along a composite of two isomorphisms of cell decompositions is the
composite of the two, whatever the orientations and first sides.  So two relabellings of
triangulated surfaces in a row are one.

## Main results

* `extendedReorient_trans`, `relabelNet_extendedRebase`, `relabelNet_trans`: the moves of graphs.
* `TuraevViro.Excision.CellRelabel.state_trans`: **states along a composite.**
* `Pieces.IsRelabelling.relabel_trans`: **two relabellings in a row.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel leftDualColours reorientState rebaseState
  base_eq_of_leftDualColours_ne_none)

section Nets

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''}

/-- **Reading for a second orientation and then for a third** is reading for the third. -/
theorem extendedReorient_trans (o q p : Orientation M) (base : F → D)
    (Z : F → Option (Center C)) (x : extendedSpace k C M o base Z) :
    extendedReorient k M q p base Z (extendedReorient k M o q base Z x) =
      extendedReorient k M o p base Z x := by
  have hag : ∀ e, agree M o p e = (agree M o q e == agree M q p e) := fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [← beq_eq_agree, ← beq_eq_agree, ← beq_eq_agree]
    cases o.1 d <;> cases q.1 d <;> cases p.1 d <;> rfl
  suffices key : (extendedReorient k M q p base Z).toLinearMap ∘ₗ
      (extendedReorient k M o q base Z).toLinearMap =
        (extendedReorient k M o p base Z).toLinearMap from LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedReorient_mk]
  rw [extendedMk_comp_signedHom (k := k) (X := reverseColour M o p X) p base Z (fun e =>
    reverseTwiceIso (agree M o q e) (agree M q p e) (agree M o p e) (hag e) (X e))]
  congr 1
  funext f
  rw [Category.assoc, Category.assoc, ← listMap_comp, ← listMap_comp]
  congr 2
  funext d
  exact reverseLeg_trans (o.1 d) (q.1 d) (p.1 d) _ _ _ (beq_eq_agree M o q d)
    (beq_eq_agree M q p d) (beq_eq_agree M o p d) (hag (M.edge d)) (X (M.edge d))

variable {o : Orientation M} {o' : Orientation M'} {o'' : Orientation M''} {base : F → D}
  {base' : F' → D'} {base'' : F'' → D''} {Z : F → Option (Center C)}
  {Z' : F' → Option (Center C)} {Z'' : F'' → Option (Center C)}

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Renaming commutes with other first sides.** -/
theorem relabelNet_extendedRebase (R : CellRelabel M M') (hZ : ∀ f, Z f = Z' (R.face f))
    (ho : ∀ d, o.1 d = o'.1 (R.dart d)) {b₂ : F → D} {b₂' : F' → D'}
    (hb : ∀ f, R.dart (base f) = base' (R.face f)) (hb₂ : ∀ f, R.dart (b₂ f) = b₂' (R.face f))
    (h : ∀ f, M.face (base f) = M.face (b₂ f)) (hY : ∀ f, Z f ≠ none → base f = b₂ f)
    (h' : ∀ f, M'.face (base' f) = M'.face (b₂' f))
    (hY' : ∀ f, Z' f ≠ none → base' f = b₂' f) (z : extendedSpace k C M o base Z) :
    relabelNet R hZ ho hb₂ k (extendedRebase k o h hY z) =
      extendedRebase k o' h' hY' (relabelNet R hZ ho hb k z) := by
  suffices key : relabelNet R hZ ho hb₂ k ∘ₗ (extendedRebase k o h hY).toLinearMap =
      (extendedRebase k o' h' hY').toLinearMap ∘ₗ relabelNet R hZ ho hb k from
    LinearMap.congr_fun key z
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, relabelNet_mk, extendedRebase_mk]
  congr 1
  funext f'
  have hleg : ∀ d, leg M o X d = leg M' o' (fun e => X (R.edge.symm e)) (R.dart d) := fun d => by
    simp only [leg, ho, ← R.map_edge, Equiv.symm_apply_apply]
  have key : ∀ (g : F) (a a' : D') (ea : R.dart (base g) = a) (ea' : R.dart (b₂ g) = a')
      (hF : M'.face a = M'.face a') (y : Option (Center C)) (hy : Z g = y)
      (hya : y ≠ none → a = a') (p : discSource y = discSource (Z g))
      (wa : (walk M (base g)).map R.dart = walk M' a)
      (wa' : (walk M (b₂ g)).map R.dart = walk M' a'),
      eqToHom p ≫ discTurn M (leg M o X) (h g) (Z g) (hY g) (ψ g) ≫
          eqToHom (listObj_eq_of_map hleg wa') =
        discTurn M' (leg M' o' fun e => X (R.edge.symm e)) hF y hya
          (eqToHom p ≫ ψ g ≫ eqToHom (listObj_eq_of_map hleg wa)) := by
    rintro g a a' rfl rfl hF y hy hya p wa wa'
    exact (discTurn_map hleg (h g) hF wa wa' hy (hY g) hya p (ψ g)).symm
  exact key (R.face.symm f') (base' f') (b₂' f')
    (by rw [hb, Equiv.apply_symm_apply]) (by rw [hb₂, Equiv.apply_symm_apply]) (h' f') (Z' f')
    (by rw [hZ, Equiv.apply_symm_apply]) (hY' f') (by rw [hZ, Equiv.apply_symm_apply])
    (map_walk_relabel R hb f') (map_walk_relabel R hb₂ f')

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **Renaming twice** is renaming along the composite. -/
theorem relabelNet_trans (R : CellRelabel M M') (R' : CellRelabel M' M'')
    (R'' : CellRelabel M M'') (hd : ∀ d, R''.dart d = R'.dart (R.dart d))
    (hZ : ∀ f, Z f = Z' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hb : ∀ f, R.dart (base f) = base' (R.face f))
    (hZ' : ∀ f, Z' f = Z'' (R'.face f)) (ho' : ∀ d, o'.1 d = o''.1 (R'.dart d))
    (hb' : ∀ f, R'.dart (base' f) = base'' (R'.face f))
    (hZ'' : ∀ f, Z f = Z'' (R''.face f)) (ho'' : ∀ d, o.1 d = o''.1 (R''.dart d))
    (hb'' : ∀ f, R''.dart (base f) = base'' (R''.face f)) (z : extendedSpace k C M o base Z) :
    relabelNet R' hZ' ho' hb' k (relabelNet R hZ ho hb k z) =
      relabelNet R'' hZ'' ho'' hb'' k z := by
  have hedge : ∀ e, R''.edge e = R'.edge (R.edge e) := fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [R''.map_edge, R.map_edge, R'.map_edge, hd]
  have hface : ∀ f, R''.face f = R'.face (R.face f) := fun f => by
    obtain ⟨d, rfl⟩ := M.face_surjective f
    rw [R''.map_face, R.map_face, R'.map_face, hd]
  suffices key : relabelNet R' hZ' ho' hb' k ∘ₗ relabelNet R hZ ho hb k =
      relabelNet R'' hZ'' ho'' hb'' k from LinearMap.congr_fun key z
  refine extendedHom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, relabelNet_mk, relabelNet_mk, relabelNet_mk]
  refine extendedMk_eq_extendedMk_of_eqToHom k _ (funext fun e => congrArg X ?_) _ _
    fun f'' q => ?_
  · rw [Equiv.eq_symm_apply, hedge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hf : R.face.symm (R'.face.symm f'') = R''.face.symm f'' := by
    rw [Equiv.eq_symm_apply, hface, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have key : ∀ g g' (_ : g = g') (s : discSource (Z g') = discSource (Z g))
      (t : boundaryWord M o base X g = boundaryWord M o base X g'),
      ψ g' = eqToHom s ≫ ψ g ≫ eqToHom t := by
    rintro g _ rfl s t
    simp
  simp only [relabelVertices, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [key _ _ hf (by rw [hf]) (by rw [hf])]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Nets

end ShortProofs.TuraevViroExtended

namespace TuraevViro.Excision.CellRelabel

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''}
  {o : Orientation M} {o' : Orientation M'} {o'' : Orientation M''}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {base'' : {b : F'' → D'' // ∀ f, M''.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {Y'' : F'' → Option (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

include hr in
omit [IsSpherical C] in
/-- **States are carried like their graphs**: re-oriented, read from the new first sides and
renamed. -/
theorem stateNetEquiv_state_pull (R : CellRelabel M M') (hY : ∀ f, Y f = Y' (R.face f))
    (hb : ∀ f, Y f ≠ none → R.dart (base.1 f) = base'.1 (R.face f))
    (x : extendedStateSpace k C M o base Y) :
    stateNetEquiv k M' o' base' Y' r (R.state k hY hb r x) =
      relabelNet R (Z := leftDualColours Y) (Z' := leftDualColours Y')
        (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
          fun Z => (ᘁZ : DrinfeldCenter C)) (hY f))
        (o := R.pullOrientation o') (fun _ => rfl)
        (base := (R.pullBase base').1) (fun _ => R.dart.apply_symm_apply _) k
        (extendedRebase k (R.pullOrientation o')
          (fun f => (base.2 f).trans ((R.pullBase base').2 f).symm)
          (base_eq_of_leftDualColours_ne_none Y (R.base_eq_pullBase hb))
          (extendedReorient k M o (R.pullOrientation o') base.1 (leftDualColours Y)
            (stateNetEquiv k M o base Y r x))) := by
  have hb₁ := R.base_eq_pullBase (base' := base') hb
  have hagree : ∀ f, R.dart ((R.pullBase base').1 f) = base'.1 (R.face f) := fun f =>
    R.dart.apply_symm_apply _
  set z := rebaseState k (R.pullOrientation o') (base := base) (base' := R.pullBase base') Y hb₁ r
    (reorientState k o (R.pullOrientation o') base Y r x) with hz
  have e : R.state k hY hb r x =
      R.state k (o := R.pullOrientation o') (o' := o') hY (fun f _ => hagree f) r z := by
    have e₁ : reorientState k (R.pullOrientation o') (R.pullOrientation o') (R.pullBase base') Y r
        z = z := (stateNetEquiv k M _ _ Y r).injective
      ((stateNetEquiv_reorientState r _ z).trans (extendedReorient_self _ _ _ _))
    have e₂ : rebaseState k (R.pullOrientation o') (base := R.pullBase base')
        (base' := R.pullBase base') Y (fun _ _ => rfl) r z = z :=
      (stateNetEquiv k M _ _ Y r).injective
        ((stateNetEquiv_rebaseState r _ z).trans (extendedRebase_self _ _ _ _))
    simp only [state_apply]
    rw [e₁, e₂]
  rw [e, ShortProofs.TuraevViroExtended.stateNetEquiv_state R r hY (fun _ => rfl) hagree hr z, hz,
    stateNetEquiv_rebaseState, stateNetEquiv_reorientState]

include hr in
omit [IsSpherical C] in
/-- **States along a composite.** -/
theorem state_trans (R : CellRelabel M M') (R' : CellRelabel M' M'') (R'' : CellRelabel M M'')
    (hd : ∀ d, R''.dart d = R'.dart (R.dart d)) (hY : ∀ f, Y f = Y' (R.face f))
    (hb : ∀ f, Y f ≠ none → R.dart (base.1 f) = base'.1 (R.face f))
    (hY' : ∀ f, Y' f = Y'' (R'.face f))
    (hb' : ∀ f, Y' f ≠ none → R'.dart (base'.1 f) = base''.1 (R'.face f))
    (hY'' : ∀ f, Y f = Y'' (R''.face f))
    (hb'' : ∀ f, Y f ≠ none → R''.dart (base.1 f) = base''.1 (R''.face f))
    (x : extendedStateSpace k C M o base Y) :
    R'.state k (o' := o'') hY' hb' r (R.state k (o' := o') hY hb r x) =
      R''.state k (o' := o'') hY'' hb'' r x := by
  have hface : ∀ f, R''.face f = R'.face (R.face f) := fun f => by
    obtain ⟨d, rfl⟩ := M.face_surjective f
    rw [R''.map_face, R.map_face, R'.map_face, hd]
  apply (stateNetEquiv k M'' o'' base'' Y'' r).injective
  rw [stateNetEquiv_state_pull r hr R', stateNetEquiv_state_pull r hr R,
    stateNetEquiv_state_pull r hr R'']
  generalize stateNetEquiv k M o base Y r x = z
  have hq : R.pullOrientation (R'.pullOrientation o'') = R''.pullOrientation o'' :=
    Subtype.ext (funext fun d => congrArg o''.1 (hd d).symm)
  have hB : ∀ f, R.dart.symm ((R'.pullBase base'').1 (R.face f)) = (R''.pullBase base'').1 f :=
    fun f => by
      show R.dart.symm (R'.dart.symm _) = R''.dart.symm _
      rw [Equiv.eq_symm_apply, hd, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hface]
  have hbq : R.pullBase (R'.pullBase base'') = R''.pullBase base'' :=
    Subtype.ext (funext hB)
  have hZR : ∀ f, leftDualColours Y f = leftDualColours Y' (R.face f) := fun f =>
    congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)
  have hZR' : ∀ f, leftDualColours Y' f = leftDualColours Y'' (R'.face f) := fun f =>
    congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY' f)
  have hnet : ∀ {b : F → D} {b' : F' → D'} (hb₀ : ∀ f, R.dart (b f) = b' (R.face f))
      (w : extendedSpace k C M (R.pullOrientation o') b (leftDualColours Y)),
      extendedReorient k M' o' (R'.pullOrientation o'') b' (leftDualColours Y')
          (relabelNet R (Z := leftDualColours Y) (Z' := leftDualColours Y') hZR
            (o := R.pullOrientation o') (fun _ => rfl) hb₀ k w) =
        relabelNet R (Z := leftDualColours Y) (Z' := leftDualColours Y') hZR
          (o := R.pullOrientation (R'.pullOrientation o'')) (fun _ => rfl) hb₀ k
          (extendedReorient k M (R.pullOrientation o')
            (R.pullOrientation (R'.pullOrientation o'')) b (leftDualColours Y) w) :=
    fun {b b'} hb₀ w =>
      (relabelNet_extendedReorient R hZR (fun _ => rfl) (fun _ => rfl) hb₀ w).symm
  refine (congrArg (fun u => relabelNet R' _ _ _ k (extendedRebase k _ _ _ u)) (hnet _ _)).trans ?_
  refine (congrArg (fun u => relabelNet R' _ _ _ k (extendedRebase k _ _ _
    (relabelNet R _ _ _ k u))) ((extendedReorient_extendedRebase _ _ _).trans
      (congrArg _ (extendedReorient_trans _ _ _ _ _ _)))).trans ?_
  refine (congrArg (relabelNet R' _ _ _ k) (relabelNet_extendedRebase R hZR (fun _ => rfl)
    (b₂ := (R.pullBase (R'.pullBase base'')).1) _ (fun _ => R.dart.apply_symm_apply _)
    (fun f => ((R.pullBase base').2 f).trans ((R.pullBase (R'.pullBase base'')).2 f).symm)
    (fun f hf => congrArg R.dart.symm (base_eq_of_leftDualColours_ne_none Y'
      (R'.base_eq_pullBase hb') (R.face f) fun h => hf ((hZR f).trans h))) _ _ _).symm).trans ?_
  refine (relabelNet_trans R R' R'' hd hZR (fun _ => rfl) _ hZR' (fun _ => rfl) _
    (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
      fun Z => (ᘁZ : DrinfeldCenter C)) (hY'' f))
    (fun d => congrArg o''.1 (hd d).symm)
    (fun f => by rw [hbq]; exact R''.dart.apply_symm_apply _) _).trans ?_
  refine (congrArg (relabelNet R'' _ _ _ k) (extendedRebase_trans _ _ _ _ _)).trans ?_
  have key : ∀ (q : Orientation M) (b₁ : {b : F → D // ∀ f, M.face (b f) = f})
      (_ : q = R''.pullOrientation o'') (_ : b₁ = R''.pullBase base'') h₁ h₂ h₃ h₄ h₅,
      relabelNet R'' h₁ (o := q) h₂ (base := b₁.1) h₃ k
          (extendedRebase k q h₄ h₅
            (extendedReorient k M o q base.1 (leftDualColours Y) z)) =
        relabelNet R'' (Z := leftDualColours Y) (Z' := leftDualColours Y'') h₁
          (o := R''.pullOrientation o'') (fun _ => rfl) (base := (R''.pullBase base'').1)
          (fun _ => R''.dart.apply_symm_apply _) k
          (extendedRebase k (R''.pullOrientation o'')
            (fun f => (base.2 f).trans ((R''.pullBase base'').2 f).symm)
            (base_eq_of_leftDualColours_ne_none Y (R''.base_eq_pullBase hb''))
            (extendedReorient k M o (R''.pullOrientation o'') base.1 (leftDualColours Y) z)) := by
    rintro q b₁ rfl rfl h₁ h₂ h₃ h₄ h₅
    rfl
  exact key _ _ hq hbq _ _ _ _ _

end TuraevViro.Excision.CellRelabel

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision

variable {n n' n'' : ℕ} {ι ι' ι'' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {K' : PreAbstractSimplicialComplex (Fin n')} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P : Set (Fin 3 → Fin n)} {P' : Set (Fin 3 → Fin n')} {P'' : Set (Fin 3 → Fin n'')}
  {v : ι → Fin n} {v' : ι' → Fin n'} {v'' : ι'' → Fin n''}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S'' : DiscClosure K'' P'' v''}
  {σ : Fin n ≃ Fin n'} {σ' : Fin n' ≃ Fin n''} {σ'' : Fin n ≃ Fin n''} {e : ι ≃ ι'}
  {e' : ι' ≃ ι''} {e'' : ι ≃ ι''} (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

include hr in
omit [IsSpherical C] in
/-- **Two relabellings in a row** are the composite one. -/
theorem relabel_trans (h : IsRelabelling S S' σ e) (h' : IsRelabelling S' S'' σ' e')
    (h'' : IsRelabelling S S'' σ'' e'') (hσ : ∀ a, σ'' a = σ' (σ a)) (he : ∀ a, e'' a = e' (e a))
    {Y₀ : ι → Center C} {Y₁ : ι' → Center C} (Y : ι'' → Center C) (hY₀ : Y₀ = Y₁ ∘ e)
    (hY₁ : Y₁ = Y ∘ e') (hY : Y₀ = Y ∘ e'') (x : S.space k Y₀) :
    h'.relabel k Y r (spaceCast k S' hY₁ (h.relabel k Y₁ r (spaceCast k S hY₀ x))) =
      h''.relabel k Y r (spaceCast k S hY x) := by
  subst hY₁ hY₀
  obtain rfl : e'' = e.trans e' := Equiv.ext he
  exact CellRelabel.state_trans r hr h.cells h'.cells h''.cells
    (fun d => Subtype.ext (Prod.ext (hσ _) (hσ _))) (h.colours_face (Y ∘ e'))
    (h.base_face (Y ∘ e')) (h'.colours_face Y) (h'.base_face Y)
    (h''.colours_face Y) (h''.base_face Y) x

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling
