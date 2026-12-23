/-
The functional of a band and the erasure of a vertex of valency two inside it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandReorient
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutVertexErase

/-!
# The functional of a band and the erasure of a vertex inside it

When the two edges at a vertex of valency two are off the spine of a band, the map with the vertex
erased has a band of the same shape, and bundling the strands at the vertex divides the functional
by the weight of one vertex.

## Main results

* `exists_wordIso_eq_eqToHom`: bundling along sides away from the vertex.
* `IsBandIn.exists_eraseVertex`: the band after the erasure.
* `IsBandIn.bandNet_eraseVertex`: the functional.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision
open scoped TensorProduct

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- Bundling along sides none of which is merged is an equality. -/
theorem exists_wordIso_eq_eqToHom (he : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (X : E → C) (f : F')
    (hf : ∀ x ∈ walk M' (base' f), isMerged M ι d x = false) :
    ∃ e, (wordIso he ho hbase X f).hom = eqToHom e := by
  have key : ∀ (a b : Bool) (x : D') (ha : isMerged M ι d x = a) (hb : o'.1 x = b), a = false →
      ∃ (y : D) (hs : sides M a (ι x) = [y])
        (e : leg M o X y = signed b (eraseVertexColour M ι d o' X (M'.edge x))),
        (legIsoAux he ho X x a b ha hb).hom =
          eqToHom (congrArg (listObj _) hs) ≫ (ρ_ _).hom ≫ eqToHom e := by
    rintro a b x ha hb rfl
    have e₁ : leg M o X (ι x) = signed b (eraseVertexColour M ι d o' X (M'.edge x)) := by
      rw [eraseVertexColour_edge_of_isMerged_eq_false he X ha, ← hb, ho]
    exact ⟨_, rfl, e₁, (Category.id_comp _).symm⟩
  have hwalk : listObj (leg M o X)
      ((walk M' (base' f)).flatMap fun y => sides M (isMerged M ι d y) (ι y)) =
      boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f := by
    refine (listObj_eq_of_map_eq ?_).trans rfl
    rw [List.map_flatMap]
    rw [List.flatMap_congr (g := fun y => [leg M' o' (eraseVertexColour M ι d o' X) y])]
    · exact List.flatMap_pure_eq_map _ _
    · intro x hx
      rw [hf x hx]
      simp only [sides, List.map_cons, List.map_nil, leg,
        eraseVertexColour_edge_of_isMerged_eq_false he X (hf x hx), ho]
  refine ⟨(congrArg (listObj (leg M o X))
    ((congrArg (walk M) (hbase f)).trans (walk_eq_flatMap_sides he (base' f)))).trans hwalk, ?_⟩
  rw [wordIso, Iso.trans_hom, blockIso_hom,
    blockMap_eq_eqToHom _ (fun x => (legIso he ho X x).hom) _
      (fun x hx => key _ _ x rfl rfl (hf x hx)) hwalk]
  simp only [castIso, eqToIso.hom, eqToHom_trans]

end Word

namespace IsBandIn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm : Type t} {κ : Type*} {S : BandShape C Rm κ}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Γ : Set E} {Γ' : Set E'} {j : Rm → D} {disc : κ → F}
  (he : M.IsVertexErasure M' ι d)

omit [MonoidalCategory C] in
include he in
/-- The old cell of the cell of a dart is the cell of the dart below. -/
theorem face_below (x : D') : M.face (ι (base'.1 (M'.face x))) = M.face (ι x) :=
  (he.face_eq_iff _ _).1 (base'.2 _)

include he in
/-- The spine and the cells after the erasure. -/
theorem keepsSpineVertex (h : IsBandIn S M o base Y Γ j disc) (hd : M.edge d ∉ Γ)
    (hd' : M.edge (M.rot d) ∉ Γ) (hΓ' : ∀ x, M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ) :
    KeepsSpineVertex he {f | Y f = none} Γ {f | Y (M.face (ι (base'.1 f))) = none} Γ' :=
  ⟨hd, hd', h.cutRim.face_mem _ hd, h.cutRim.face_mem _ hd',
    fun x => by simp only [Set.mem_ofPred_eq, face_below he x], hΓ'⟩

include he in
/-- **The band after the erasure of a vertex of valency two inside it.** -/
theorem exists_eraseVertex (h : IsBandIn S M o base Y Γ j disc) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    (hd : M.edge d ∉ Γ) (hd' : M.edge (M.rot d) ∉ Γ)
    (hΓ' : ∀ x, M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ) :
    ∃ (j' : Rm → D') (disc' : κ → F'), (∀ b, ι (j' b) = j b) ∧
      (∀ i, M.face (ι (base'.1 (disc' i))) = disc i) ∧
      IsBandIn S M' o' base' (fun f => Y (M.face (ι (base'.1 f)))) Γ' j' disc' := by
  have hk := h.keepsSpineVertex (base' := base') he hd hd' hΓ'
  obtain ⟨j', hj, hr⟩ := h.cutRim.exists_eraseVertex hk
  have hψ : ∀ f, ∃ f', M.face (ι (base'.1 f')) = f := fun f =>
    ⟨he.faceEquiv.symm f, by
      rw [← he.faceEquiv_face, base'.2, Equiv.apply_symm_apply]⟩
  choose up hup using fun i => hψ (disc i)
  refine ⟨j', up, hj, hup, hr, fun b => ?_, fun a b e => ?_, fun i => ?_, fun f hf => ?_,
    fun i => ?_⟩
  · rw [ho, hk.flip_apply_of_mem (hj b ▸ h.cutRim.edge_rim b), hj, h.sign_eq]
  · exact h.disc_injective (by rw [← hup a, e, hup b])
  · rw [hup]
    exact h.colour_eq i
  · obtain ⟨i, hi⟩ := h.exists_disc _ hf
    refine ⟨i, ?_⟩
    rw [← base'.2 (up i), ← base'.2 f, he.face_eq_iff, hup i, hi]
  · refine List.map_injective_iff.2 he.injective ?_
    have hw : ∀ x ∈ walk M' (base'.1 (up i)), sides M (isMerged M ι d x) (ι x) = [ι x] :=
      fun x hx => by
        have hx' : M.face (ι x) = disc i :=
          ((he.face_eq_iff _ _).1 ((mem_walk_iff M' _ _).1 hx)).trans (hup i)
        rw [hk.isMerged_eq_false (h.edge_mem_of_ne_none
          (by rw [hx', h.colour_eq i]; exact Option.some_ne_none _))]
        rfl
    have hwalk : walk M (base.1 (disc i)) = (walk M' (base'.1 (up i))).map ι := by
      rw [← hup i, hbase, walk_eq_flatMap_sides he, List.flatMap_congr hw]
      exact List.flatMap_pure_eq_map _ _
    rw [← hwalk, ← h.side_eq i, List.map_map]
    exact List.map_congr_left fun b _ => by
      rw [Function.comp_apply, hk.flip_apply_of_mem (hj b ▸ h.cutRim.edge_rim b), hj]

end IsBandIn

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type t} [Finite Rm] {κ : Type*} [Fintype κ] {S : BandShape C Rm κ}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Γ : Set E} {Γ' : Set E'} {j : Rm → D} {j' : Rm → D'}
  {disc : κ → F} {disc' : κ → F'}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) {w : k}
  (he : M.IsVertexErasure M' ι d) (h : IsBandIn S M o base Y Γ j disc)
  (h' : IsBandIn S M' o' base' (fun f => Y (M.face (ι (base'.1 f)))) Γ' j' disc')
  (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
  (hd : M.edge d ∉ Γ) (hd' : M.edge (M.rot d) ∉ Γ)
  (hΓ' : ∀ x, M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ) (hj : ∀ b, ι (j' b) = j b)
  (hdisc : ∀ i, M.face (ι (base'.1 (disc' i))) = disc i)
  (hs : h.cutRim.IsCutSphere k C o base) (hs' : h'.cutRim.IsCutSphere k C o' base')
  (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)

namespace IsBandIn

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Fintype κ] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
include he hj in
/-- One vertex fewer lies off the rim. -/
theorem card_inner_eraseVertex :
    Nat.card {x : V // ∀ b, M.vert (j b) ≠ x} =
      Nat.card {x : V' // ∀ b, M'.vert (j' b) ≠ x} + 1 := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hrim : ∀ b, M.vert (j b) ≠ M.vert d := fun b e => by
    have hmem : M.vert (j b) ∈ Set.range he.vertMap :=
      ⟨M'.vert (j' b), by rw [he.vertMap_vert, hj]⟩
    rw [he.range_vertMap] at hmem
    exact hmem e
  have hset : {x : V | ∀ b, M.vert (j b) ≠ x} =
      insert (M.vert d) (he.vertMap '' {x : V' | ∀ b, M'.vert (j' b) ≠ x}) := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases e : x = M.vert d
      · exact Or.inl e
      · obtain ⟨x', rfl⟩ : x ∈ Set.range he.vertMap := by rw [he.range_vertMap]; exact e
        exact Or.inr ⟨x', fun b eb => hx b (by rw [← hj, ← he.vertMap_vert, eb]), rfl⟩
    · rintro (rfl | ⟨x', hx', rfl⟩)
      · exact hrim
      · exact fun b eb => hx' b (he.vertMap_injective (by rw [he.vertMap_vert, hj, eb]))
  rw [← Set.coe_ofPred, ← Set.coe_ofPred, Nat.card_coe_set_eq, Nat.card_coe_set_eq, hset,
    Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ he.vertMap_injective]
  · rintro ⟨x', -, e⟩
    have : he.vertMap x' ∈ Set.range he.vertMap := ⟨x', rfl⟩
    rw [he.range_vertMap, e] at this
    exact this rfl

include he h h' ho hbase hd hd' hΓ' hj hdisc in
/-- **Bundling the strands at a vertex inside the band divides its functional by the weight of
one vertex.** -/
theorem bandNet_eraseVertex (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    h.bandNet hs g θ r w x =
      w * h'.bandNet hs' g θ r w
        (extendedEraseVertexNet k (Y' := leftDualColours fun f => Y (M.face (ι (base'.1 f))))
          he ho hbase base'.2 (fun _ => rfl) x) := by
  suffices h.bandNet hs g θ r w = w • (h'.bandNet hs' g θ r w).comp
      (extendedEraseVertexNet k (Y' := leftDualColours fun f => Y (M.face (ι (base'.1 f))))
        he ho hbase base'.2 (fun _ => rfl)) from
    (LinearMap.congr_fun this x).trans rfl
  refine netHom_ext_out r fun l φ => ?_
  have hk := h.keepsSpineVertex (base' := base') he hd hd' hΓ'
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let below : E' → E := fun e => M.edge (ι (posDart M' o' e))
  have hbelow : ∀ x, M'.edge x ∈ Γ' → below (M'.edge x) = M.edge (ι x) := fun x hx => by
    have hp : M'.edge (posDart M' o' (M'.edge x)) ∈ Γ' := by
      rw [edge_posDart]
      exact hx
    show M.edge (ι (posDart M' o' (M'.edge x))) = M.edge (ι x)
    rcases (M'.edge_eq_iff (posDart M' o' (M'.edge x)) x).1 (edge_posDart M' o' _) with e | e
    · rw [← e]
    · conv_rhs => rw [e, hk.flip_apply_of_mem ((hΓ' _).1 hp), M.edge_flip_eq]
  have hX : ∀ e ∈ Γ', eraseVertexColour M ι d o' (fun e => (l e).out) e = (l (below e)).out := by
    intro e he'
    obtain ⟨x, rfl⟩ := M'.edge_surjective e
    rw [hbelow x he', eraseVertexColour_edge_of_isMerged_eq_false he _
      (hk.isMerged_eq_false ((hΓ' x).1 he'))]
  have hprod : ∏ᶠ e ∈ Γ', r.1 (l (below e)) = ∏ᶠ e ∈ Γ, r.1 (l e) := by
    have himage : below '' Γ' = Γ := by
      ext e
      refine ⟨?_, fun h₁ => ?_⟩
      · rintro ⟨e', he', rfl⟩
        obtain ⟨x, rfl⟩ := M'.edge_surjective e'
        rw [hbelow x he']
        exact (hΓ' x).1 he'
      · obtain ⟨y, rfl⟩ := M.edge_surjective e
        obtain ⟨x, rfl⟩ := hk.mem_range_of_mem h₁
        exact ⟨M'.edge x, (hΓ' x).2 h₁, hbelow x ((hΓ' x).2 h₁)⟩
    have hinj : Set.InjOn below Γ' := by
      intro a ha b hb e
      obtain ⟨x, rfl⟩ := M'.edge_surjective a
      obtain ⟨y, rfl⟩ := M'.edge_surjective b
      rw [hbelow x ha, hbelow y hb] at e
      rcases (M.edge_eq_iff _ _).1 e with e | e
      · rw [he.injective e]
      · rw [← hk.flip_apply_of_mem ((hΓ' x).1 ha)] at e
        rw [he.injective e, M'.edge_flip_eq]
    rw [← himage, finprod_mem_image hinj]
  have hne : ∏ᶠ e ∈ Γ, r.1 (l e) ≠ 0 := by
    classical
    rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _)]
    exact Finset.prod_ne_zero_iff.2 fun e _ => ne_zero_of_sq_smul_id_eq_dim k (r.2 (l e))
  refine mul_left_cancel₀ hne ?_
  rw [h.bandNet_mk hs g θ r w _ l fun _ _ => rfl, card_inner_eraseVertex he hj,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, mul_left_comm]
  refine Eq.trans ?_ (congrArg (fun y => w * (_ * h'.bandNet hs' g θ r w y))
    (extendedEraseVertexNet_mk k (Y' := leftDualColours fun f => Y (M.face (ι (base'.1 f))))
      he ho hbase base'.2 (fun _ => rfl) _ φ)).symm
  rw [← hprod, h'.bandNet_mk hs' g θ r w _ (fun e => l (below e)) hX, pow_succ', mul_assoc]
  refine congrArg (fun y => w * (_ * y)) ?_
  have hlam : rimColour M' j' (eraseVertexColour M ι d o' fun e => (l e).out) =
      rimColour M j fun e => (l e).out := funext fun b => by
    have hb : M'.edge (M'.flip (j' b)) ∈ Γ' := by
      rw [M'.edge_flip_eq]
      exact h'.cutRim.edge_rim b
    rw [rimColour, rimColour, hX _ hb, hbelow _ hb,
      hk.flip_apply_of_mem ((hΓ' _).1 (h'.cutRim.edge_rim b)), hj]
  have hin : ∀ f, restrictVertices (base' := base'.1)
      (Y' := leftDualColours fun f => Y (M.face (ι (base'.1 f)))) (fun _ => rfl) φ f =
      φ (M.face (ι (base'.1 f))) := fun f => Category.id_comp _
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [h.cutRim.cutScalar_vertexErasure h'.cutRim hk hj ho hbase IsFusion.unit_end hs hs']
    have hg : (fun q => (g (rimColour M j fun e => (l e).out) q ≫
          eqToHom (h.rootObj_eq _ q)) ≫
            eqToHom (h.cutRim.rootWord_eraseVertex h'.cutRim hk hj ho _ q)) =
        fun q => g (rimColour M' j' (eraseVertexColour M ι d o' fun e => (l e).out)) q ≫
          eqToHom (h'.rootObj_eq _ q) := funext fun q =>
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
        (eqToHom_congr_family (fun lam => g lam q) hlam.symm _ _))
    rw [hg]
    refine h'.cutRim.cutScalar_congr hs' _ _ fun f (hf : Y (M.face (ι (base'.1 f))) = none) => ?_
    simp only [discHollow, dif_pos hf, Category.assoc]
    have aux : ∀ {y : Option (Center C)} (hy : y = none) {W W' : C} (v : 𝟙_ C ⟶ discWord y W)
        (m : W ⟶ W') (p : discWord y W = W) (q : discWord y W' = W'),
        (v ≫ discMap y m) ≫ eqToHom q = v ≫ eqToHom p ≫ m := by
      intro y hy W W' v m p q
      subst hy
      simp only [discMap]
      exact (Category.comp_id _).trans (congrArg (v ≫ ·) (Category.id_comp m).symm)
    refine Eq.trans (aux hf (stateVertices (k := k) (fun e => (l e).out) φ _) _ _
      (discWord_of_eq_none hf _)).symm (congrArg (· ≫ _) ?_)
    exact (stateVertex_comp_discMap k _ _ _).trans
      (congrArg (stateVertex k _) (congrArg (· ≫ _) (hin f)).symm)
  · refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨e, hW⟩ := exists_wordIso_eq_eqToHom (o := o) he ho hbase (fun e => (l e).out)
      (disc' i) fun x hx => hk.isMerged_eq_false (h.edge_mem_of_ne_none (by
        rw [(he.face_eq_iff _ _).1 ((mem_walk_iff M' _ _).1 hx), hdisc i, h.colour_eq i]
        exact Option.some_ne_none _))
    have key : ∀ {lam lam' : Rm → C} (e : lam' = lam) {f : F} (hf : f = disc i) {W' : C}
        (q : discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f) = W')
        (p : discWord (Y (disc i)) (boundaryWord M o base.1 (fun e => (l e).out) (disc i)) =
          S.discObj lam i) (p' : W' = S.discObj lam' i),
        θ lam i (stateVertices (k := k) (fun e => (l e).out) φ (disc i) ≫ eqToHom p) =
          θ lam' i ((stateVertices (k := k) (fun e => (l e).out) φ f ≫ eqToHom q) ≫
            eqToHom p') := by
      intro lam lam' e f hf W' q p p'
      subst e hf q
      simp
    rw [key hlam (hdisc i) (congrArg (discWord _) e) (h.discObj_eq _ i) (h'.discObj_eq _ i)]
    refine congrArg (θ _ i) (congrArg (· ≫ _) ?_)
    rw [← discMap_eqToHom (Y (M.face (ι (base'.1 (disc' i))))) e, ← hW]
    exact (stateVertex_comp_discMap k _ _ _).trans (congrArg (stateVertex k _)
      (congrArg (fun v => v ≫ (wordIso he ho hbase (fun e => (l e).out) (disc' i)).hom)
        (hin (disc' i))).symm)

end IsBandIn

end ShortProofs.TuraevViroExtended
