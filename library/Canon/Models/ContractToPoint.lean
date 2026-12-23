import Canon.Models.FinalPoint.LastExtend

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace ContractToPoint

open SSet

/-- The `Δ¹`-coordinate of an `m`-simplex `s` of `Δ¹` at the vertex `j`, in `{0, 1}`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
abbrev coord {m : ℕ} (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌) (j : Fin (m + 1)) : Fin 2 :=
  (stdSimplex.objEquiv s).toOrderHom j

/-- An element of `Fin 2` other than `1` is `0`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl h

/-- The coordinate of a simplex of `Δ¹` is monotone: below a vertex with coordinate other than
`1`, the coordinate is not `1` either.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem coord_ne_one_of_le {m : ℕ} (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌) {i j : Fin (m + 1)}
    (hij : i ≤ j) (hj : coord s j ≠ 1) : coord s i ≠ 1 := by
  have h := (stdSimplex.objEquiv s).toOrderHom.monotone hij
  change coord s i ≤ coord s j at h
  rw [eq_zero_of_ne_one hj] at h
  rw [le_antisymm h (Fin.zero_le _)]
  exact Fin.zero_ne_one

/-- The coordinate of a simplex of `Δ¹` is a tail: it is `1` exactly from some `k` on.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem coord_tail {m : ℕ} (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌) :
    ∃ k ≤ m + 1, ∀ j : Fin (m + 1), coord s j = 1 ↔ k ≤ j.val :=
  sVal_tail (n := 0) ((s, stdSimplex.obj₀Equiv.symm 0 |> fun v =>
    (Δ[0] : SSet.{u + 1}).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op v) :
      (Δ[1] ⊗ Δ[0] : SSet.{u + 1}) _⦋m⦌)

/-- Two `m`-simplices of `Δ¹` with the same coordinates are equal.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem stdSimplex_one_ext {m : ℕ} {s t : (Δ[1] : SSet.{u + 1}) _⦋m⦌}
    (h : ∀ j, coord s j = coord t j) : s = t := by
  apply stdSimplex.objEquiv.injective
  ext j : 3
  exact h j

/-- The monotone map `[m] ⟶ [m + 1]` of `s`: `j ↦ j` where `s j = 0`, `j ↦ m + 1` where
`s j = 1`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def cutMap {m : ℕ} (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌) : ⦋m⦌ ⟶ ⦋m + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun j => if coord s j = 1 then Fin.last (m + 1) else j.castSucc
      monotone' := fun i j hij => by
        change (if coord s i = 1 then Fin.last (m + 1) else i.castSucc) ≤
          (if coord s j = 1 then Fin.last (m + 1) else j.castSucc)
        by_cases hj : coord s j = 1
        · rw [if_pos hj]
          exact Fin.le_last _
        · rw [if_neg hj, if_neg (coord_ne_one_of_le s hij hj)]
          exact Fin.castSucc_le_castSucc_iff.mpr hij }

/-- The simplex `F` with every vertex where `s = 1` replaced by `Δ⁰`: the face of `lastExt F`
along `cutMap s`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def cut {m : ℕ} (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌) (F : Spc.{u} _⦋m⦌) : Spc.{u} _⦋m⦌ :=
  Spc.{u}.map (cutMap s).op (lastExt F)

/-- Where `s = 1`, the vertex of `cut s F` is `Δ⁰`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem cut_obj {m : ℕ} (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌) (F : Spc.{u} _⦋m⦌) {j : Fin (m + 1)}
    (hj : coord s j = 1) : (cut s F).obj ⟨⟨j⟩⟩ = ptK.{u} := by
  have h : (cutMap s).toOrderHom j = Fin.last (m + 1) := if_pos hj
  change (lastExt F).obj ⟨⟨(cutMap s).toOrderHom j⟩⟩ = ptK.{u}
  rw [h]
  exact lastExt_obj_last F

/-- On a face where `s = 0`, `cut s F` agrees with `F`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem cut_face {m p : ℕ} (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌) (F : Spc.{u} _⦋m⦌)
    (ψ : ⦋p⦌ ⟶ ⦋m⦌) (hψ : ∀ j, coord s (ψ.toOrderHom j) ≠ 1) :
    Spc.{u}.map ψ.op (cut s F) = Spc.{u}.map ψ.op F := by
  have e : ψ ≫ cutMap s = ψ ≫ initSeg (Nat.le_succ m) := by
    ext j : 3
    change (if coord s (ψ.toOrderHom j) = 1 then Fin.last (m + 1) else (ψ.toOrderHom j).castSucc)
      = _
    rw [if_neg (hψ j)]
    rfl
  rw [cut, ← Functor.map_comp_apply, ← op_comp, e, op_comp, Functor.map_comp_apply,
    lastExt_initSeg]

/-- Two simplices of `S` all of whose vertices are `Δ⁰` are equal.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem eq_of_obj_pt {m : ℕ} (F G : Spc.{u} _⦋m⦌) (hF : ∀ j : Fin (m + 1), F.obj ⟨⟨j⟩⟩ = ptK.{u})
    (hG : ∀ j : Fin (m + 1), G.obj ⟨⟨j⟩⟩ = ptK.{u}) : F = G :=
  tailExt m 0 (Nat.zero_le _) F G (fun j _ => ⟨hF j, hG j⟩) fun _ _ h => absurd h (by omega)

/-- `cut` is natural: it commutes with the simplicial operators.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem cut_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (s : (Δ[1] : SSet.{u + 1}) _⦋m⦌)
    (F : Spc.{u} _⦋m⦌) :
    cut ((Δ[1] : SSet.{u + 1}).map θ.op s) (Spc.{u}.map θ.op F) =
      Spc.{u}.map θ.op (cut s F) := by
  obtain ⟨k, hk, hs⟩ := coord_tail ((Δ[1] : SSet.{u + 1}).map θ.op s)
  refine tailExt m' k hk _ _ (fun j hj => ⟨cut_obj _ _ ((hs j).2 hj), ?_⟩) fun k' h hk' => ?_
  · change (cut s F).obj ⟨⟨θ.toOrderHom j⟩⟩ = ptK.{u}
    exact cut_obj s F ((hs j).2 hj)
  · have hlow : ∀ j : Fin (k' + 1),
        coord ((Δ[1] : SSet.{u + 1}).map θ.op s) ((initSeg h).toOrderHom j) ≠ 1 := fun j h1 => by
      have := (hs _).1 h1
      have hj := j.isLt
      change k ≤ j.val at this
      omega
    rw [cut_face _ _ (initSeg h) hlow, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, cut_face s F (initSeg h ≫ θ) hlow]

/-- The contraction of `g : A ⟶ S` onto `Δ⁰`: the map `Δ¹ ⊗ A ⟶ S`, `(s, a) ↦ cut s (g a)`.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def contract {A : SSet.{u + 1}} (g : A ⟶ Spc.{u}) : Δ[1] ⊗ A ⟶ Spc.{u} where
  app n := TypeCat.ofHom fun q => cut (m := n.unop.len) q.1 (g.app n q.2)
  naturality n n' θ := by
    obtain ⟨n⟩ := n
    obtain ⟨n'⟩ := n'
    induction n using SimplexCategory.rec with
    | _ m =>
    induction n' using SimplexCategory.rec with
    | _ m' =>
    ext q
    change cut ((Δ[1] : SSet.{u + 1}).map θ q.1) (g.app _ (A.map θ q.2)) =
      Spc.{u}.map θ (cut q.1 (g.app _ q.2))
    rw [NatTrans.naturality_apply]
    exact cut_map θ.unop q.1 (g.app _ q.2)

/-- The value of the contraction at a simplex `(s, a)`.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem contract_app {A : SSet.{u + 1}} (g : A ⟶ Spc.{u}) {m : ℕ}
    (q : (Δ[1] ⊗ A : SSet.{u + 1}) _⦋m⦌) : (contract g).app _ q = cut q.1 (g.app _ q.2) :=
  rfl

/-- The coordinates of a constant simplex of `Δ¹`.
See more: Lurie, Higher Topos Theory, §1.1.5.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem coord_const {A : SSet.{u + 1}} (i : Fin 2) {m : ℕ} (a : A _⦋m⦌) (j : Fin (m + 1)) :
    coord ((const (stdSimplex.obj₀Equiv.symm i) : A ⟶ Δ[1]).app _ a) j = i :=
  rfl

/-- At the end `0`, the contraction of `g` is `g`.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem contract_zero {A : SSet.{u + 1}} (g : A ⟶ Spc.{u}) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ contract g = g := by
  ext ⟨n⟩ a
  induction n using SimplexCategory.rec with
  | _ m =>
  change cut ((const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]).app _ a) (g.app _ a) = g.app _ a
  have h := cut_face ((const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]).app _ a) (g.app _ a)
    (𝟙 _) fun j => by
      rw [coord_const]
      exact Fin.zero_ne_one
  rwa [op_id, Functor.map_id_apply, Functor.map_id_apply] at h

/-- At the end `1`, the contraction of `g` is constant at `Δ⁰`.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem contract_one {A : SSet.{u + 1}} (g : A ⟶ Spc.{u}) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ contract g = const pt.{u} := by
  ext ⟨n⟩ a
  induction n using SimplexCategory.rec with
  | _ m =>
  exact eq_of_obj_pt _ _ (fun j => cut_obj _ _ (coord_const 1 a j)) fun _ => rfl

/-- The contraction is the only map `Δ¹ ⊗ A ⟶ S` that is `g` at `0` and constant at `Δ⁰` at `1`.
See more: Lurie, Higher Topos Theory, Definition 1.2.12.1.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem eq_contract {A : SSet.{u + 1}} {g : A ⟶ Spc.{u}} (H : Δ[1] ⊗ A ⟶ Spc.{u})
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ H = g)
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ H = const pt.{u}) :
    H = contract g := by
  ext ⟨n⟩ q
  induction n using SimplexCategory.rec with
  | _ m =>
  obtain ⟨k, hk, hs⟩ := coord_tail q.1
  refine tailExt m k hk _ _ (fun j hj => ⟨?_, cut_obj q.1 _ ((hs j).2 hj)⟩) fun k' h hk' => ?_
  · let v : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.const ⦋0⦌ ⦋m⦌ j
    have hv : (Δ[1] ⊗ A : SSet.{u + 1}).map v.op q =
        (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 A)).app _ (A.map v.op q.2) :=
      Prod.ext (stdSimplex_one_ext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        exact (hs j).2 hj) rfl
    have e := NatTrans.naturality_apply H v.op q
    rw [hv, ← NatTrans.comp_app_apply, h1] at e
    exact (congrArg (fun B : Spc.{u} _⦋0⦌ => B.obj ⟨⟨0⟩⟩) e).symm
  · have hlow : ∀ j : Fin (k' + 1), coord q.1 ((initSeg h).toOrderHom j) ≠ 1 := fun j h1 => by
      have := (hs _).1 h1
      have hj := j.isLt
      change k ≤ j.val at this
      omega
    have hv : (Δ[1] ⊗ A : SSet.{u + 1}).map (initSeg h).op q =
        (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A)).app _ (A.map (initSeg h).op q.2) :=
      Prod.ext (stdSimplex_one_ext fun i => eq_zero_of_ne_one (hlow i)) rfl
    have e := NatTrans.naturality_apply H (initSeg h).op q
    have e0 := NatTrans.naturality_apply g (initSeg h).op q.2
    change Spc.{u}.map (initSeg h).op (H.app _ q) =
      Spc.{u}.map (initSeg h).op (cut q.1 (g.app _ q.2))
    rw [cut_face q.1 _ (initSeg h) hlow, ← e, ← e0, hv, ← NatTrans.comp_app_apply, h0]

end ContractToPoint
