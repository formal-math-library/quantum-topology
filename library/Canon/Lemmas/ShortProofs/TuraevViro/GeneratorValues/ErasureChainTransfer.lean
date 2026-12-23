/-
Chains of vertex erasures for other orientations and along isomorphisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseReorient
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureSquares
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.VertexRelabel

/-!
# Transfer of chains of vertex erasures

A chain of vertex erasures is also one for every orientation that agrees at the erased vertices,
and an isomorphism of decompositions carries it to every chain at the corresponding vertices.
Both changes commute with the composite map, and with each other.

## Main results

* `relabelNet_extendedReorient`: renaming commutes with reading for another orientation.
* `VertexChain.exists_reorient`: another orientation.
* `VertexChain.exists_relabel`: corresponding chains.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)}

/-- **Renaming commutes with reading for another orientation.** -/
theorem relabelNet_extendedReorient (R : CellRelabel M M') (hZ : ∀ f, Z f = Z' (R.face f))
    {p : Orientation M} {p' : Orientation M'} (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hp : ∀ d, p.1 d = p'.1 (R.dart d)) (hb : ∀ f, R.dart (base f) = base' (R.face f))
    (z : extendedSpace k C M o base Z) :
    relabelNet R hZ hp hb k (extendedReorient k M o p base Z z) =
      extendedReorient k M' o' p' base' Z' (relabelNet R hZ ho hb k z) := by
  suffices key : relabelNet R hZ hp hb k ∘ₗ (extendedReorient k M o p base Z).toLinearMap =
      (extendedReorient k M' o' p' base' Z').toLinearMap ∘ₗ relabelNet R hZ ho hb k from
    LinearMap.congr_fun key z
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, relabelNet_mk, extendedReorient_mk]
  have hedge : ∀ d, R.edge.symm (M'.edge (R.dart d)) = M.edge d := fun d =>
    R.edge.symm_apply_eq.2 (R.map_edge d).symm
  have hag : ∀ e, agree M o p (R.edge.symm e) = agree M' o' p' e := fun e => by
    obtain ⟨d, rfl⟩ := M'.edge_surjective e
    obtain ⟨d, rfl⟩ := R.dart.surjective d
    rw [hedge, ← beq_eq_agree, ← beq_eq_agree, ho, hp]
  have hX : (fun e => reverseColour M o p X (R.edge.symm e)) =
      reverseColour M' o' p' fun e => X (R.edge.symm e) :=
    funext fun e => by simp only [reverseColour, hag]
  refine extendedMk_eq_extendedMk_of_eqToHom k _ hX _ _ fun f' q => ?_
  have hleg : ∀ d, leg M p (reverseColour M o p X) d =
      leg M' p' (reverseColour M' o' p' fun e => X (R.edge.symm e)) (R.dart d) := fun d => by
    rw [← hX]
    simp only [leg, hp, hedge]
  have hleg₀ : ∀ d, leg M o X d = leg M' o' (fun e => X (R.edge.symm e)) (R.dart d) := fun d => by
    simp only [leg, ho, hedge]
  have hmap := map_walk_relabel R hb f'
  have key := listMap_eqToHom_map R.dart (fun d => (reverseLegIso M o p X d).hom)
    (fun y => (reverseLegIso M' o' p' (fun e => X (R.edge.symm e)) y).hom)
    (fun d => by
      refine ⟨hleg₀ d, hleg d, ?_⟩
      have k₁ : ∀ (b b' s s' : Bool) (A A' : C) (t t' : Bool) (hb : s = b) (hb' : s' = b')
          (hA : A' = A) (ht : t' = t) (u : (b == b') = t) (u' : (s == s') = t')
          (e₁ : signed b A = signed s A')
          (e₂ : signed b' (cond t A (Aᘁ : C)) = signed s' (cond t' A' (A'ᘁ : C))),
          (reverseLeg b b' t u A).hom ≫ eqToHom e₂ =
            eqToHom e₁ ≫ (reverseLeg s s' t' u' A').hom := by
        rintro b b' s s' A A' t t' rfl rfl rfl rfl u u' e₁ e₂
        simp
      exact k₁ _ _ _ _ _ _ _ _ (ho d).symm (hp d).symm (congrArg X (hedge d))
        ((hag _).symm.trans (congrArg _ (hedge d))) (beq_eq_agree M o p d)
        (beq_eq_agree M' o' p' (R.dart d)) (hleg₀ d) (hleg d))
    hmap (listObj_eq_of_map hleg₀ hmap) (listObj_eq_of_map hleg hmap)
  simp only [relabelVertices, Category.assoc, eqToHom_trans]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) key)

/-- **A chain for another orientation that agrees at the erased vertices.** -/
theorem VertexChain.exists_reorient {ι : D' → D} {l : List D}
    {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (P : VertexChain k M o base Z M' o' base' Z' ι l T) {p : Orientation M}
    (hl : ∀ v ∈ l, p.1 v = o.1 v ∧ p.1 (M.rot v) = o.1 (M.rot v)) :
    ∃ (p' : Orientation M')
      (T' : extendedSpace k C M p base Z →ₗ[k] extendedSpace k C M' p' base' Z'),
      VertexChain k M p base Z M' p' base' Z' ι l T' ∧
        ∀ z, extendedReorient k M' o' p' base' Z' (T z) =
          T' (extendedReorient k M o p base Z z) := by
  induction P with
  | refl => exact ⟨p, LinearMap.id, .refl .., fun z => rfl⟩
  | step h ho hbase hbase₁ hY P₁ ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ v ι l T
    obtain ⟨hv, hv'⟩ := hl v List.mem_cons_self
    have hne : ∀ x, isMerged M κ v x = false → κ (M₁.flip x) = M.flip (κ x) := fun x hx =>
      h.flip_apply x (fun e => by rw [(isMerged_eq_true_iff x).2 (Or.inl e)] at hx; cases hx)
        fun e => by rw [(isMerged_eq_true_iff x).2 (Or.inr e)] at hx; cases hx
    let p₁ : Orientation M₁ := ⟨fun x => p.1 (κ x), fun x => by
      show p.1 (κ (M₁.flip x)) = !p.1 (κ x)
      cases hx : isMerged M κ v x with
      | false => rw [hne x hx, p.2]
      | true =>
        have hval := o₁.2 x
        rw [ho, ho] at hval
        rcases (isMerged_eq_true_iff x).1 hx with e | e
        · rw [h.flip_apply_flip x e] at hval ⊢
          rw [e] at hval ⊢
          simpa only [o.2, p.2, hv, hv'] using hval
        · rw [h.flip_apply_flip_rot x e] at hval ⊢
          rw [e] at hval ⊢
          simpa only [o.2, p.2, hv, hv'] using hval⟩
    obtain ⟨p', T', hP, hT⟩ := ih (p := p₁) fun u hu => by
      obtain ⟨a, b⟩ := hl (κ u) (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
      exact ⟨a.trans (ho u).symm, by
        show p.1 (κ (M₁.rot u)) = _
        rw [ho, h.rot_apply]
        exact b⟩
    refine ⟨p', T' ∘ₗ extendedEraseVertexNet k h (o' := p₁) (fun _ => rfl) hbase hbase₁ hY,
      .step h (o₁ := p₁) (fun _ => rfl) hbase hbase₁ hY hP, fun z => (hT _).trans ?_⟩
    exact congrArg T'
      (extendedReorient_extendedEraseVertexNet h ho (fun _ => rfl) hv.symm hv'.symm k hbase
        hbase₁ hY z)

omit [PivotalCategoryB C] in
/-- **An isomorphism carries a chain to every chain at the corresponding vertices.** -/
theorem VertexChain.exists_relabel {ι : D' → D} {l : List D}
    {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    {P₀ Q G H P₁ Q₁ G₁ H₁ : Type t} [Finite P₀] [Finite P₁]
    {N : CombinatorialMapB P₀ Q G H} {N' : CombinatorialMapB P₁ Q₁ G₁ H₁}
    {u : Orientation N} {u' : Orientation N'} {bn : H → P₀} {bn' : H₁ → P₁}
    {W : H → Option (Center C)} {W' : H₁ → Option (Center C)} {κ : P₁ → P₀} {L : List P₀}
    {S : extendedSpace k C N u bn W →ₗ[k] extendedSpace k C N' u' bn' W'}
    (P' : VertexChain k N u bn W N' u' bn' W' κ L S) (R : CellRelabel M N)
    (hZ : ∀ f, Z f = W (R.face f)) (ho : ∀ d, o.1 d = u.1 (R.dart d))
    (hb : ∀ f, R.dart (base f) = bn (R.face f)) (hL : l.map R.dart = L) :
    ∃ (R' : CellRelabel M' N') (hZ' : ∀ f, Z' f = W' (R'.face f))
      (ho' : ∀ d, o'.1 d = u'.1 (R'.dart d)) (hb' : ∀ f, R'.dart (base' f) = bn' (R'.face f)),
      (∀ x, R.dart (ι x) = κ (R'.dart x)) ∧
        ∀ z, relabelNet R' hZ' ho' hb' k (T z) = S (relabelNet R hZ ho hb k z) := by
  induction P generalizing P₀ Q G H with
  | refl =>
    subst hL
    cases P' with
    | refl => exact ⟨R, hZ, ho, hb, fun _ => rfl, fun _ => rfl⟩
  | step h hι hbase hbase₁ hY Q₁' ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ₁ v ι l T _
    cases P' with
    | refl => simp at hL
    | step h' hκ hbn hbn₁ hW P₁' =>
      rename_i N₀ V₀ E₀ F₀ _ M₀ o₀ base₀ W₀ l₀ κ₀ v₀ ι₀ T₀
      rw [List.map_cons, List.cons.injEq] at hL
      obtain ⟨hv, hmap⟩ := hL
      subst hv
      obtain ⟨R₁, hd⟩ := exists_cellRelabel_vertexErasure R h h'
      have ho₁ : ∀ x, o₁.1 x = o₀.1 (R₁.dart x) := fun x => by rw [hι, ho, hd, ← hκ]
      have hface : ∀ f, R.face (M.face (κ₁ (base₁ f))) = N.face (κ₀ (base₀ (R₁.face f))) :=
        fun f => by
          rw [R.map_face, hd]
          refine (h'.face_eq_iff _ _).1 ?_
          rw [← R₁.map_face, hbase₁, hbn₁]
      have hb₁ : ∀ f, R₁.dart (base₁ f) = base₀ (R₁.face f) := fun f => h'.injective (by
        rw [← hd, ← hbase, hb, hface, hbn])
      have hZ₁ : ∀ f, Z₁ f = W₀ (R₁.face f) := fun f => by rw [← hY, hZ, hface, hW]
      have hl₁ : l.map R₁.dart = l₀ := List.map_injective_iff.2 h'.injective (by
        rw [← hmap, List.map_map, List.map_map]
        exact List.map_congr_left fun x _ => (hd x).symm)
      obtain ⟨R', hZ', ho', hb', hd', hT⟩ := ih P₁' R₁ hZ₁ ho₁ hb₁ hl₁
      refine ⟨R', hZ', ho', hb', fun x => ?_, fun z => (hT _).trans ?_⟩
      · exact (hd _).trans (congrArg κ₀ (hd' x))
      · exact congrArg T₀ (relabelNet_extendedEraseVertexNet R R₁ hd ho ho₁ k h h' hι hκ hb hb₁
          hbase hbn hbase₁ hbn₁ hY hW hZ hZ₁ z)

end ShortProofs.TuraevViroExtended
