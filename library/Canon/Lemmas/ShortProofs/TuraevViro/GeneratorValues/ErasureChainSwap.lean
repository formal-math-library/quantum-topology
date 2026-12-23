/-
Chains of vertex erasures with two blocks exchanged.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainSquare
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainTransfer

/-!
# Exchanging blocks of a chain

A chain splits at every place of its list, and begins at every decomposition isomorphic to its
first one.  So two neighbouring blocks of vertices with no edge between them may be exchanged in
a chain, without changing where it ends or the composite map.

## Main definitions

* `reflRelabel`: the identity of a decomposition.

## Main results

* `relabelNet_refl`: renaming along the identity.
* `VertexChain.exists_split`: the beginning and the rest of a chain.
* `VertexChain.exists_transport`: a chain begun at an isomorphic decomposition.
* `VertexChain.exists_swap`: **two blocks exchanged**.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [Preadditive C] [Linear k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- The identity of a decomposition. -/
def reflRelabel (M : CombinatorialMapB D V E F) : CellRelabel M M :=
  ⟨.refl D, .refl V, .refl E, .refl F, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

/-- Renaming along the identity changes nothing. -/
theorem relabelNet_refl (hZ : ∀ f, Z f = Z ((reflRelabel M).face f))
    (ho : ∀ d, o.1 d = o.1 ((reflRelabel M).dart d))
    (hb : ∀ f, (reflRelabel M).dart (base f) = base ((reflRelabel M).face f))
    (x : extendedSpace k C M o base Z) : relabelNet (reflRelabel M) hZ ho hb k x = x := by
  suffices key : relabelNet (reflRelabel M) hZ ho hb k = LinearMap.id from LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  rw [relabelNet_mk, LinearMap.id_apply]
  refine congrArg (extendedMk k M o base Z X) (funext fun f => ?_)
  simp [relabelVertices, reflRelabel]
  exact (congrArg (· ≫ ψ f) (eqToHom_refl _ rfl)).trans (Category.id_comp _)

omit [RigidCategory C] in
/-- **A chain splits at every place of its list.** -/
theorem VertexChain.exists_split [RightRigidCategory C]
    {o : Orientation M} {o' : Orientation M'}
    {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (P : VertexChain k M o base Z M' o' base' Z' ι l T) : ∀ a b : List D, l = a ++ b →
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (o₁ : Orientation M₁) (base₁ : F₁ → D₁) (Z₁ : F₁ → Option (Center C)) (κ : D₁ → D)
      (ν : D' → D₁) (b₁ : List D₁)
      (T₁ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₁ o₁ base₁ Z₁)
      (T₂ : extendedSpace k C M₁ o₁ base₁ Z₁ →ₗ[k] extendedSpace k C M' o' base' Z'),
      VertexChain k M o base Z M₁ o₁ base₁ Z₁ κ a T₁ ∧
        VertexChain k M₁ o₁ base₁ Z₁ M' o' base' Z' ν b₁ T₂ ∧ b₁.map κ = b ∧
          (∀ x, ι x = κ (ν x)) ∧ ∀ z, T z = T₂ (T₁ z) := by
  induction P with
  | refl M o base Z =>
    intro a b e
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    exact ⟨_, _, _, _, inferInstance, M, o, base, Z, id, id, [], .id, .id, .refl .., .refl .., rfl,
      fun _ => rfl, fun _ => rfl⟩
  | step h ho hbase hbase₁ hY P₁ ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ v ι l T
    intro a b e
    rcases a with _ | ⟨x, a⟩
    · exact ⟨D, V, E, F, ‹_›, M, o, base, Z, id, κ ∘ ι, v :: l.map κ, .id, _, .refl ..,
        .step h ho hbase hbase₁ hY P₁, by simpa using e, fun _ => rfl, fun _ => rfl⟩
    rw [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨a', b', rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
    obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, Z₂, κ₂, ν, b₁, U₁, U₂, H₁, H₂, hb, hι, hT⟩ :=
      ih a' b' rfl
    exact ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, o₂, base₂, Z₂, κ ∘ κ₂, ν, b₁, _, U₂,
      .step h ho hbase hbase₁ hY H₁, H₂, by rw [← hb, List.map_map],
      fun x => congrArg κ (hι x), fun z => hT _⟩

/-- **A chain begun at an isomorphic decomposition.** -/
theorem VertexChain.exists_transport (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    (hl : l ≠ []) {Dn Vn En Fn : Type t} [Finite Dn] {N : CombinatorialMapB Dn Vn En Fn}
    {u : Orientation N} {bn : Fn → Dn} {W : Fn → Option (Center C)}
    (R : CellRelabel N M) (hW : ∀ f, W f = Z (R.face f))
    (hu : ∀ d, u.1 d = o.1 (R.dart d)) (hb : ∀ f, R.dart (bn f) = base (R.face f)) :
    ∃ (ι' : D' → Dn) (L : List Dn)
      (T' : extendedSpace k C N u bn W →ₗ[k] extendedSpace k C M' o' base' Z'),
      VertexChain k N u bn W M' o' base' Z' ι' L T' ∧ L.map R.dart = l ∧
        (∀ x, R.dart (ι' x) = ι x) ∧ ∀ z, T' z = T (relabelNet R hW hu hb k z) := by
  cases P with
  | refl => exact absurd rfl hl
  | step h ho hbase hbase₁ hY P₁ =>
    rename_i D₁ V₁ E₁ F₁ _ M₁ o₁ base₁ Z₁ l₁ κ v ι₁ T₁
    let κ' : D₁ → Dn := fun x => R.dart.symm (κ x)
    have hR : ∀ x, R.dart (κ' x) = κ x := fun x => R.dart.apply_symm_apply _
    have h' : N.IsVertexErasure M₁ κ' (R.dart.symm v) := by
      refine ⟨?_, ?_, ?_, fun a b e => h.injective (R.dart.symm.injective e), ?_, fun x => ?_,
        fun x hx hx' => ?_, fun x hx => ?_⟩
      · apply R.dart.injective
        rw [R.map_rot, R.map_rot, Equiv.apply_symm_apply, h.rot_rot]
      · intro e
        refine h.rot_ne ?_
        have := congrArg R.dart e
        rwa [R.map_rot, Equiv.apply_symm_apply] at this
      · intro e
        refine h.rot_ne_flip ?_
        have := congrArg R.dart e
        rwa [R.map_rot, R.map_flip, Equiv.apply_symm_apply] at this
      · ext y
        have : y ∈ Set.range κ' ↔ R.dart y ∈ Set.range κ := by
          simp only [Set.mem_range, κ', Equiv.symm_apply_eq]
        rw [this, h.range_eq]
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Equiv.eq_symm_apply]
        rw [← R.dart.apply_eq_iff_eq (x := y) (y := N.rot _), R.map_rot, Equiv.apply_symm_apply]
      · apply R.dart.injective
        rw [R.map_rot, hR, hR, h.rot_apply]
      · apply R.dart.injective
        rw [R.map_flip, hR, hR]
        refine h.flip_apply x (fun e => hx (R.dart.injective ?_))
          fun e => hx' (R.dart.injective ?_)
        · rw [R.map_flip, hR, Equiv.apply_symm_apply, e]
        · rw [R.map_flip, R.map_rot, hR, Equiv.apply_symm_apply, e]
      · apply R.dart.injective
        rw [hR, R.map_flip, R.map_rot, Equiv.apply_symm_apply]
        refine h.flip_apply_flip x ?_
        rw [← hR x, hx, R.map_flip, Equiv.apply_symm_apply]
    have ho' : ∀ x, o₁.1 x = u.1 (κ' x) := fun x => by rw [hu, hR, ho]
    have hface : ∀ f, R.face (N.face (κ' (base₁ f))) = M.face (κ (base₁ f)) := fun f => by
      rw [R.map_face, hR]
    have hbase' : ∀ f, bn (N.face (κ' (base₁ f))) = κ' (base₁ f) := fun f => by
      apply R.dart.injective
      rw [hb, hR, hface, hbase]
    have hY' : ∀ f, W (N.face (κ' (base₁ f))) = Z₁ f := fun f => by rw [hW, hface, hY]
    refine ⟨fun x => κ' (ι₁ x), R.dart.symm v :: l₁.map κ', _,
      .step h' ho' hbase' hbase₁ hY' P₁, ?_, fun x => hR _, fun z => congrArg T₁ ?_⟩
    · rw [List.map_cons, List.map_map, Equiv.apply_symm_apply]
      exact congrArg _ (List.map_congr_left fun x _ => hR x)
    · have e := relabelNet_extendedEraseVertexNet R (reflRelabel M₁) (ι := κ') (κ := κ)
        (fun x => hR x) hu (fun _ => rfl) k h' (by simpa using h) ho' ho hb (fun _ => rfl)
        hbase' hbase hbase₁ hbase₁ hY' hY hW (fun _ => rfl) z
      have key : ∀ v' (_ : v' = v) (h'' : M.IsVertexErasure M₁ κ v')
          (y : extendedSpace k C M o base Z),
          extendedEraseVertexNet k h'' ho hbase hbase₁ hY y =
            extendedEraseVertexNet k h ho hbase hbase₁ hY y := by
        rintro _ rfl h'' y
        rfl
      exact ((relabelNet_refl _ _ _ _).symm.trans e).trans
        (key _ (R.dart.apply_symm_apply v) _ _)

/-- **Two neighbouring blocks exchanged.** -/
theorem VertexChain.exists_swap {a b c : List D}
    (P : VertexChain k M o base Z M' o' base' Z' ι (a ++ b ++ c) T)
    (hc : c ≠ []) {Db Vb Eb Fb : Type t} [Finite Db] {Mb : CombinatorialMapB Db Vb Eb Fb}
    {ob : Orientation Mb} {baseb : Fb → Db} {Zb : Fb → Option (Center C)} {κb : Db → D}
    {Tb : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C Mb ob baseb Zb}
    (Pb : VertexChain k M o base Z Mb ob baseb Zb κb b Tb)
    (hsep : ∀ v ∈ b, ∀ u ∈ a, ∀ x ∈ [v, M.flip v, M.flip (M.rot v)], x ≠ u ∧ x ≠ M.rot u) :
    ∃ (T' : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'),
      VertexChain k M o base Z M' o' base' Z' ι (b ++ a ++ c) T' ∧ ∀ z, T' z = T z := by
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, Z₂, κ₂, ν₂, c₂, U₂, W₂, H₂, G₂, hc₂, hι₂, hT₂⟩ :=
    P.exists_split (a ++ b) c rfl
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, Z₁, κ₁, ν₁, b₁, U₁, W₁, H₁, -, -, -, -⟩ :=
    H₂.exists_split a b rfl
  obtain ⟨Dm, Vm, Em, Fm, _, N, p, cN, WN, κ', ι', la', l', A', B', PA, PB, hsq, hla', hl', hAB⟩ :=
    H₁.exists_chainSquare Pb fun v hv =>
      ⟨(H₁.mem_range_iff k _).2 fun u hu => hsep v hv u hu _ (by simp),
        (H₁.mem_range_iff k _).2 fun u hu => hsep v hv u hu _ (by simp),
        (H₁.mem_range_iff k _).2 fun u hu => hsep v hv u hu _ (by simp)⟩
  obtain ⟨R, hZR, hoR, hbR, hdR, hTR⟩ := (H₁.trans PA).exists_relabel H₂ (reflRelabel M)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by
      rw [hla']
      exact List.map_id _)
  have hc₂' : c₂ ≠ [] := fun e => hc (by rw [← hc₂, e, List.map_nil])
  obtain ⟨ν', L, U', H', hL, hν', hU'⟩ :=
    G₂.exists_transport hc₂' R hZR hoR hbR
  have hd : ∀ x, κb (ι' x) = κ₂ (R.dart x) := fun x => (hsq x).symm.trans (hdR x)
  refine ⟨U' ∘ₗ (B' ∘ₗ Tb), ?_, fun z => ?_⟩
  · have H := (Pb.trans PB).trans H'
    rw [hl', show L.map (κb ∘ ι') = c by
      rw [← hc₂, ← hL, List.map_map]; exact List.map_congr_left fun x _ => hd x] at H
    rw [show ι = (κb ∘ ι') ∘ ν' from funext fun x => by
      rw [hι₂, Function.comp_apply, Function.comp_apply, hd, hν']]
    exact H
  · simp only [LinearMap.comp_apply]
    rw [hU', hT₂, ← hAB]
    have e := hTR z
    exact congrArg W₂ (e.trans (congrArg U₂ (relabelNet_refl _ _ _ _)))

end ShortProofs.TuraevViroExtended
