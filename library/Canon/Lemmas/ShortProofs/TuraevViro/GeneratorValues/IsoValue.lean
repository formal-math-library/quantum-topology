/-
Sphere values along an isomorphism of cell decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PlanValue
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorEvaluation

/-!
# Sphere values along an isomorphism of cell decompositions

A bijection of the darts that commutes with the two permutations carries graphs on one
decomposition to graphs on the other.  Erasing one edge of the first and the corresponding edge of
the second gives the same decomposition and the same graph, so the two graphs have the same
sphere value.

## Main results

* `CombinatorialMapB.IsEdgeErasure.of_equiv`: an erasure seen from an isomorphic decomposition.
* `sphereValue_mk_of_equiv`: the value of a graph carried along the isomorphism.
-/

universe w v u t

noncomputable section

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace ShortProofs.TuraevViroExtended

open TuraevViro.Excision (contract_eq eqToHom_congr_family)

variable {D V E F D' V' E' F' D₀ V₀ E₀ F₀ : Type t} [Finite D] [Finite D'] [Finite D₀]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {ι : D₀ → D} {d : D} {ε : D' ≃ D}

/-- The face step commutes with an isomorphism. -/
theorem equiv_next (hrot : ∀ x, ε (M'.rot x) = M.rot (ε x))
    (hflip : ∀ x, ε (M'.flip x) = M.flip (ε x)) (x : D') :
    ε ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip) (ε x) := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hflip, Equiv.Perm.eq_inv_iff_eq, ← hrot,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- The faces correspond under an isomorphism. -/
theorem face_equiv_iff (hrot : ∀ x, ε (M'.rot x) = M.rot (ε x))
    (hflip : ∀ x, ε (M'.flip x) = M.flip (ε x)) (x y : D') :
    M.face (ε x) = M.face (ε y) ↔ M'.face x = M'.face y := by
  have h : M.rot⁻¹ * M.flip = ε.permCongr (M'.rot⁻¹ * M'.flip) := Equiv.ext fun z => by
    rw [Equiv.permCongr_apply, equiv_next hrot hflip, Equiv.apply_symm_apply]
  rw [M.face_eq_iff, M'.face_eq_iff, h]
  refine exists_congr fun i => ?_
  rw [show (ε.permCongr (M'.rot⁻¹ * M'.flip)) ^ i =
    ε.permCongr ((M'.rot⁻¹ * M'.flip) ^ i) from (map_zpow ε.permCongrHom _ i).symm,
    Equiv.permCongr_apply, Equiv.symm_apply_apply, ε.apply_eq_iff_eq]

/-- The walks correspond under an isomorphism. -/
theorem map_walk_equiv (hrot : ∀ x, ε (M'.rot x) = M.rot (ε x))
    (hflip : ∀ x, ε (M'.flip x) = M.flip (ε x)) (x : D') :
    (walk M' x).map ε = walk M (ε x) := by
  have hs : ∀ n, ε ((⇑(M'.rot⁻¹ * M'.flip))^[n] x) = (⇑(M.rot⁻¹ * M.flip))^[n] (ε x) := fun n =>
    Function.Semiconj.iterate_right (fun y => equiv_next hrot hflip y) n x
  have hp : Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) x =
      Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (ε x) := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
    show (⇑(M'.rot⁻¹ * M'.flip))^[n] x = x ↔ (⇑(M.rot⁻¹ * M.flip))^[n] (ε x) = ε x
    rw [← hs, ε.apply_eq_iff_eq]
  simp only [walk, ← hp]
  exact map_iterate_eq_iterate fun n _ => hs n

/-- An erasure seen from an isomorphic decomposition. -/
theorem _root_.CombinatorialMapB.IsEdgeErasure.of_equiv (h : M.IsEdgeErasure M₀ ι d)
    (hrot : ∀ x, ε (M'.rot x) = M.rot (ε x)) (hflip : ∀ x, ε (M'.flip x) = M.flip (ε x)) :
    M'.IsEdgeErasure M₀ (fun x => ε.symm (ι x)) (ε.symm d) := by
  have hd : ε (M'.flip (ε.symm d)) = M.flip d := by rw [hflip, Equiv.apply_symm_apply]
  have hiter : ∀ (n : ℕ) (x : D'), ε (M'.rot^[n] x) = M.rot^[n] (ε x) := fun n x =>
    Function.Semiconj.iterate_right (fun y => hrot y) n x
  refine ⟨fun e => h.vert_ne ?_, fun e => h.face_ne ?_, ε.symm.injective.comp h.injective, ?_,
    fun x => ε.injective ?_, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := (M'.vert_eq_iff _ _).1 e
    refine (M.vert_eq_iff _ _).2 ⟨i, ?_⟩
    have hr : M.rot = ε.permCongr M'.rot := Equiv.ext fun z => by
      rw [Equiv.permCongr_apply, hrot, Equiv.apply_symm_apply]
    rw [hr, show (ε.permCongr M'.rot) ^ i = ε.permCongr (M'.rot ^ i) from
      (map_zpow ε.permCongrHom _ i).symm, Equiv.permCongr_apply, hi, hd]
  · rw [← ε.apply_symm_apply d, ← hflip]
    exact (face_equiv_iff hrot hflip _ _).2 e
  · ext x
    rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      have hy : ι y ∈ ({d, M.flip d} : Set D)ᶜ := h.range_eq ▸ Set.mem_range_self y
      rintro (e | e)
      · exact hy (Or.inl (ε.symm.injective e))
      · exact hy (Or.inr (Set.mem_singleton_iff.2 (by
          rw [← ε.apply_symm_apply (ι y), show ε.symm (ι y) = M'.flip (ε.symm d) from e, hd])))
    · intro hx
      have hx' : ε x ∈ Set.range ι := by
        rw [h.range_eq]
        rintro (e | e)
        · exact hx (Or.inl (by rw [← e, Equiv.symm_apply_apply]))
        · exact hx (Or.inr (ε.injective (e.trans hd.symm)))
      obtain ⟨y, hy⟩ := hx'
      exact ⟨y, (congrArg ε.symm hy).trans (ε.symm_apply_apply x)⟩
  · rw [hflip, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h.flip_apply]
  · obtain ⟨n, hn, hm⟩ := h.rot_apply x
    refine ⟨n, ε.injective ?_, fun m hlt => ?_⟩
    · rw [hiter, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hn]
    · rcases hm m hlt with e | e
      · exact Or.inl (ε.injective (by rw [hiter, Equiv.apply_symm_apply, Equiv.apply_symm_apply, e]))
      · exact Or.inr (ε.injective (by rw [hiter, Equiv.apply_symm_apply, hd]; exact e))

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {X : E → C} {X' : E' → C}

omit [Linear k C] [MonoidalLinear k C] [MonoidalPreadditive C] in
/-- Merged vertices of graphs carried along an isomorphism. -/
theorem mergedVertex_of_equiv {o₀ : Orientation M₀} {base₀ : F₀ → D₀}
    (hc : EraseCompatible M M₀ ι d o o₀ base base₀)
    (hc' : EraseCompatible M' M₀ (fun x => ε.symm (ι x)) (ε.symm d) o' o₀ base' base₀)
    (hrot : ∀ x, ε (M'.rot x) = M.rot (ε x)) (hflip : ∀ x, ε (M'.flip x) = M.flip (ε x))
    (ho : ∀ x, o'.1 x = o.1 (ε x)) (hX : ∀ x, X' (M'.edge x) = X (M.edge (ε x)))
    {fm : F' → F} (hfm : ∀ x, M.face (ε x) = fm (M'.face x))
    (hwalk : ∀ f, (walk M' (base' f)).map ε = walk M (base (fm f)))
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) (ψ' : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base' X' f)
    (hψ : ∀ f, ψ' f = ψ (fm f) ≫
      eqToHom (listObj_eq_of_map (P' := leg M' o' X') (leg_map ho hX) (hwalk f)).symm)
    (f : F₀) (e : boundaryWord M₀ o₀ base₀ (fun e => X (hc.1.edgeMap e)) f =
      boundaryWord M₀ o₀ base₀ (fun e => X' (hc'.1.edgeMap e)) f) :
    mergedVertex hc X ψ f ≫ eqToHom e = mergedVertex hc' X' ψ' f := by
  rw [mergedVertex_eq_eraseVertex, mergedVertex_eq_eraseVertex]
  have hs : ε ((M'.rot⁻¹ * M'.flip) (ε.symm d)) = (M.rot⁻¹ * M.flip) d := by
    rw [equiv_next hrot hflip, Equiv.apply_symm_apply]
  by_cases hx : ι (base₀ f) = (M.rot⁻¹ * M.flip) d
  · have hx' : ε.symm (ι (base₀ f)) = (M'.rot⁻¹ * M'.flip) (ε.symm d) :=
      ε.injective (by rw [hs, Equiv.apply_symm_apply, hx])
    have hd : ε (M'.flip (ε.symm d)) = M.flip d := by rw [hflip, Equiv.apply_symm_apply]
    have hf : fm (M'.face (ε.symm d)) = M.face d := by rw [← hfm, Equiv.apply_symm_apply]
    have hf' : fm (M'.face (M'.flip (ε.symm d))) = M.face (M.flip d) := by rw [← hfm, hd]
    have hw : (walk M' (ε.symm d)).map ε = walk M d := by
      have := hwalk (M'.face (ε.symm d))
      rwa [hc'.2.2.1, hf, hc.2.2.1] at this
    have hw' : (walk M' (M'.flip (ε.symm d))).map ε = walk M (M.flip d) := by
      have := hwalk (M'.face (M'.flip (ε.symm d)))
      rwa [hc'.2.2.2.1, hf', hc.2.2.2.1] at this
    have hev : legPairing o' X' (ε.symm d) = eqToHom (congrArg₂ (fun P Q : C => P ⊗ Q)
        ((leg_map ho hX (M'.flip (ε.symm d))).trans (congrArg (leg M o X) hd))
        ((leg_map ho hX (ε.symm d)).trans (congrArg (leg M o X) (ε.apply_symm_apply d)))) ≫
          legPairing o X d := by
      rw [← pairTo_flip, ← pairTo_flip, pairTo_map ε.injective hflip ho hX]
      have key : ∀ {a b a' b' : D} (ha : a = a') (hb : b = b') {Z : C}
          (p : Z = leg M o X a ⊗ leg M o X b) (q : Z = leg M o X a' ⊗ leg M o X b'),
          eqToHom p ≫ pairTo o X a b = eqToHom q ≫ pairTo o X a' b' := by
        intro a b a' b' ha hb Z p q
        subst ha hb
        rfl
      exact key hd (ε.apply_symm_apply d) _ _
    simp only [eraseVertex, dif_pos hx, dif_pos hx']
    have key := contract_eq (A := leg M o X) (B := leg M o X) (emb := id)
      (A₁ := leg M' o' X') (ι₁ := ε) (fun _ => rfl) (leg_map ho hX)
      (x := d) (y := M.flip d) (x₁ := ε.symm d) (y₁ := M'.flip (ε.symm d))
      (l₁ := (walk M d).tail) (l₂ := (walk M (M.flip d)).tail)
      (m₁ := (walk M' (ε.symm d)).tail) (m₂ := (walk M' (M'.flip (ε.symm d))).tail)
      (ε.apply_symm_apply d) hd
      (by rw [List.map_id, List.map_tail, hw]) (by rw [List.map_id, List.map_tail, hw'])
      (hev := hev)
      (ψ (M.face d) ≫ (castIso (leg M o X) hc.walk_face).hom)
      (ψ (M.face (M.flip d)) ≫ (castIso (leg M o X) hc.walk_face_flip).hom)
      (ψ₁ := ψ' (M'.face (ε.symm d)) ≫ (castIso _ hc'.walk_face).hom)
      (ψ₂ := ψ' (M'.face (M'.flip (ε.symm d))) ≫ (castIso _ hc'.walk_face_flip).hom)
      (e₁ := (congrArg (listObj (leg M o X)) hc.walk_face).symm.trans
        ((congrArg (boundaryWord M o base X) hf.symm).trans
          ((listObj_eq_of_map (P' := leg M' o' X') (leg_map ho hX) (hwalk _)).symm.trans
            (congrArg (listObj (leg M' o' X')) hc'.walk_face))))
      (e₂ := (congrArg (listObj (leg M o X)) hc.walk_face_flip).symm.trans
        ((congrArg (boundaryWord M o base X) hf'.symm).trans
          ((listObj_eq_of_map (P' := leg M' o' X') (leg_map ho hX) (hwalk _)).symm.trans
            (congrArg (listObj (leg M' o' X')) hc'.walk_face_flip))))
      (hψ₁ := by
        rw [hψ, eqToHom_congr_family ψ hf _ ((congrArg (boundaryWord M o base X) hf.symm).trans
          (listObj_eq_of_map (P' := leg M' o' X') (leg_map ho hX) (hwalk _)).symm)]
        simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans])
      (hψ₂ := by
        rw [hψ, eqToHom_congr_family ψ hf' _ ((congrArg (boundaryWord M o base X) hf'.symm).trans
          (listObj_eq_of_map (P' := leg M' o' X') (leg_map ho hX) (hwalk _)).symm)]
        simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans])
      (p := (hc'.listObj_new (fun b e => signed b (X' e)) f hx').symm)
      (q := (hc.listObj_new (fun b e => signed b (X e)) f hx).symm.trans e)
    simp only [Category.assoc, eqToHom_trans] at key ⊢
    exact key.symm
  · have hx' : ε.symm (ι (base₀ f)) ≠ (M'.rot⁻¹ * M'.flip) (ε.symm d) := fun h =>
      hx (by rw [← ε.apply_symm_apply (ι (base₀ f)), h, hs])
    simp only [eraseVertex, dif_neg hx, dif_neg hx', Category.assoc, eqToHom_trans]
    rw [hψ]
    simp only [Category.assoc, eqToHom_trans]
    exact eqToHom_congr_family ψ (by rw [← hfm, Equiv.apply_symm_apply]) _ _

variable (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)

include hbase hbase' in
/-- **A graph carried along an isomorphism of decompositions has the same sphere value**, when
some edge can be erased. -/
theorem sphereValue_mk_of_equiv (hrot : ∀ x, ε (M'.rot x) = M.rot (ε x))
    (hflip : ∀ x, ε (M'.flip x) = M.flip (ε x)) (ho : ∀ x, o'.1 x = o.1 (ε x))
    (hX : ∀ x, X' (M'.edge x) = X (M.edge (ε x)))
    {fm : F' → F} (hfm : ∀ x, M.face (ε x) = fm (M'.face x))
    (hb : ∀ f, ε (base' f) = base (fm f))
    (hv : M.vert d ≠ M.vert (M.flip d)) (hf : M.face d ≠ M.face (M.flip d))
    (h : HasSphereValue k C M o base) (h' : HasSphereValue k C M' o' base')
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    sphereValue h (extendedMk k M o base (fun _ => none) X ψ) =
      sphereValue h' (extendedMk k M' o' base' (fun _ => none) X' fun f => ψ (fm f) ≫
        eqToHom (listObj_eq_of_map (P' := leg M' o' X') (leg_map ho hX)
          ((map_walk_equiv hrot hflip _).trans (congrArg (walk M) (hb f)))).symm) := by
  have hwalk : ∀ f, (walk M' (base' f)).map ε = walk M (base (fm f)) := fun f =>
    (map_walk_equiv hrot hflip _).trans (congrArg (walk M) (hb f))
  obtain ⟨D₀, V₀, E₀, F₀, _, M₀, ι, he⟩ := M.exists_isEdgeErasure hv hf
  obtain ⟨-, ⟨base₀, hbase₀⟩⟩ := nonempty_orientation_and_firstSides M₀
  let b := splitFirstSide he base₀
  have hbM : ∀ f, M.face (b f) = f := face_splitFirstSide he hbase₀
  let b' : F' → D' := fun f => ε.symm (b (fm f))
  have hbM' : ∀ f, M'.face (b' f) = f := fun f => by
    obtain ⟨x, rfl⟩ := M'.face_surjective f
    refine (face_equiv_iff hrot hflip _ _).1 ?_
    rw [Equiv.apply_symm_apply, hbM, hfm]
  have hc := eraseCompatible_split_merged he hbase₀ o
  have hc' : EraseCompatible M' M₀ (fun x => ε.symm (ι x)) (ε.symm d) o'
      (restrictOrientation he o) b' (mergedFirstSide he base₀) := by
    have hd : ε (M'.flip (ε.symm d)) = M.flip d := by rw [hflip, Equiv.apply_symm_apply]
    refine ⟨he.of_equiv hrot hflip, fun x => ?_, ?_, ?_, hc.2.2.2.2.1, fun f => ?_⟩
    · rw [ho, Equiv.apply_symm_apply]
      exact hc.2.1 x
    · show ε.symm (b _) = _
      rw [← hfm, Equiv.apply_symm_apply]
      exact congrArg ε.symm hc.2.2.1
    · show ε.symm (b _) = _
      rw [← hfm, hd]
      exact (congrArg ε.symm hc.2.2.2.1).trans (ε.symm_apply_eq.2 hd.symm)
    · refine (hc.2.2.2.2.2 f).imp (fun h => ?_) fun h => ?_
      · exact ε.injective (by rw [Equiv.apply_symm_apply, equiv_next hrot hflip,
          Equiv.apply_symm_apply, h])
      · show ε.symm (b _) = _
        rw [← hfm, Equiv.apply_symm_apply]
        exact congrArg ε.symm h
  have hwalk' : ∀ f, (walk M' (b' f)).map ε = walk M (b (fm f)) := fun f => by
    rw [show b (fm f) = ε (b' f) from (ε.apply_symm_apply _).symm]
    exact map_walk_equiv hrot hflip _
  have h₁ : HasSphereValue k C M o b :=
    (hasSphereValue_choices_iff k o fun f => (hbase f).trans (hbM f).symm).1 h
  have h₁' : HasSphereValue k C M' o' b' :=
    (hasSphereValue_choices_iff k o' fun f => (hbase' f).trans (hbM' f).symm).1 h'
  have h₀ := (hasSphereValue_eraseEdge_iff hc).1 h₁
  refine (sphereValue_mk_rebase (fun f => (hbase f).trans (hbM f).symm) h h₁ X ψ).trans
    ((Eq.trans ?_ (sphereValue_mk_rebase (fun f => (hbase' f).trans (hbM' f).symm) h' h₁' X'
      _).symm))
  rw [sphereValue_mk_eraseEdge hc h₁ h₀, sphereValue_mk_eraseEdge hc' h₁' h₀]
  refine congrArg (sphereValue h₀) (extendedMk_eq_extendedMk_of_eqToHom k (fun _ => none)
    (funext fun e => ?_) _ _ fun f e => mergedVertex_of_equiv hc hc' hrot hflip ho hX hfm hwalk'
      _ _ (fun g => ?_) f e)
  · obtain ⟨x, rfl⟩ := M₀.edge_surjective e
    rw [hc.1.edgeMap_edge, hc'.1.edgeMap_edge, hX, Equiv.apply_symm_apply]
  · have key := turnWalk_map (M := M) (M' := M') (ι := ε) (A := leg M' o' X') (B := leg M o X)
      (leg_map ho hX) ((hbase' g).trans (hbM' g).symm)
      (hfm (base' g) ▸ hfm (b' g) ▸ congrArg fm ((hbase' g).trans (hbM' g).symm))
      (by rw [hwalk g, hb g]) (by rw [hwalk' g]; exact congrArg (walk M) (ε.apply_symm_apply _).symm)
      (ψ (fm g) ≫ eqToHom (listObj_eq_of_map (P' := leg M' o' X') (leg_map ho hX) (hwalk g)).symm)
    rw [← cancel_mono (eqToHom (listObj_eq_of_map (P' := leg M' o' X') (leg_map ho hX) (hwalk' g)))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at key ⊢
    have tw : ∀ {a a' c c' : D} (ha : a = c) (ha' : a' = c') (p : M.face a = M.face a')
        (q : M.face c = M.face c') (φ : 𝟙_ C ⟶ listObj (leg M o X) (walk M a))
        (r : listObj (leg M o X) (walk M a) = listObj (leg M o X) (walk M c)),
        turnWalk M (leg M o X) q (φ ≫ eqToHom r) = turnWalk M (leg M o X) p φ ≫
          eqToHom (congrArg (fun z => listObj (leg M o X) (walk M z)) ha') := by
      rintro a a' _ _ rfl rfl p q φ r
      simp
    rw [tw (hb g).symm (ε.apply_symm_apply (b (fm g))).symm
      ((hbase (fm g)).trans (hbM (fm g)).symm)] at key
    have key2 := congrArg (fun z => z ≫ eqToHom (congrArg
      (fun z => listObj (leg M o X) (walk M z)) (ε.apply_symm_apply (b (fm g))))) key
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at key2 ⊢
    exact key2.symm

end ShortProofs.TuraevViroExtended
