/-
Contractions in the capping resolution: the last hole and one hole at a time.
-/
import Canon.Lemmas.StableMappingClass.Closing.Excision

/-!
# Contractions of the capping resolution

Doubling the hole `i` contracts the total chains with one coefficient complex for each hole
(`holes_acyclic`), and doubling the last hole contracts the chains of `G (p + 1)` onto those of
`G 0` (`lastHole_qis`).  With excision this makes the total chains in the induced chains compute
those in the induced chains over `Q` (`fibreToClosed_qis`).
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

/-- Collapsing commutes with maps of squares. -/
theorem collapse_natural {E G E' G' : Type} [Group E] [Group G] [Group E'] [Group G']
    {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (p : E →* G) (p' : E' →* G')
    (fE : E →* E') (f : G →* G') (hp : ∀ e, p' (fE e) = f (p e))
    (μ : G →* AddMonoid.End M) (μ' : G' →* AddMonoid.End M') (F : M →+ M')
    (hF : ∀ g m, F (μ g m) = μ' (f g) (F m))
    (base : GHom fE (modCx (μ.comp p)) (modCx (μ'.comp p'))) (hbase : ∀ m, base.hom.f m = F m)
    (x : Chains (induced p μ)) :
    (collapse p' μ').f ((inducedMap p p' fE f hp μ μ' F hF).chains.f x) =
      base.chains.f ((collapse p μ).f x) := by
  refine chains_ext ((collapse p' μ').f.comp (inducedMap p p' fE f hp μ μ' F hF).chains.f)
    (base.chains.f.comp (collapse p μ).f) (fun j g v => ?_) x
  simp only [AddMonoidHom.comp_apply]
  rw [chains_gen, collapse_inc, collapse_inc]
  split_ifs with hj
  · let b0 : GHom fE (modCx (indAction (M := M) p)) (modCx (indAction (M := M') p')) :=
      modHom _ _ (indMap f F) fun e x => by
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single γ m => simp [hp]
    change (untwist p' μ').chains.f (b0.chains.f v) = base.chains.f ((untwist p μ).chains.f v)
    rw [← chains_comp (untwist p' μ') b0 v, ← chains_comp base (untwist p μ) v]
    refine chains_congr (MonoidHom.ext fun _ => rfl) ((untwist p' μ').comp b0)
      (base.comp (untwist p μ)) (fun w => ?_) v
    change untwistMap μ' (indMap f F w) = base.hom.f (untwistMap μ w)
    rw [hbase]
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single γ m => simp [hF]
  · rw [map_zero]

/-- The vector with `c` in the hole `k` and zero in the others. -/
def holeVec {A : Type} [AddCommGroup A] {n : ℕ} (k : Fin n) : A →+ (Fin n → A) :=
  AddMonoidHom.single (fun _ => A) k

/-- The vector of one hole in that hole. -/
@[simp]
theorem holeVec_same {A : Type} [AddCommGroup A] {n : ℕ} (k : Fin n) (c : A) :
    holeVec k c k = c :=
  Pi.single_eq_same (M := fun _ => A) k c

/-- The vector of one hole in another hole. -/
theorem holeVec_ne {A : Type} [AddCommGroup A] {n : ℕ} {k l : Fin n} (h : l ≠ k) (c : A) :
    holeVec k c l = 0 :=
  Pi.single_eq_of_ne (M := fun _ => A) h c

/-- The vector of one hole seen from a face. -/
theorem holeVec_succAbove {A : Type} [AddCommGroup A] {n : ℕ} (i : Fin (n + 1)) (l : Fin n)
    (c : A) : (fun m => holeVec (i.succAbove l) c (i.succAbove m)) = holeVec l c := by
  funext m
  rcases eq_or_ne m l with rfl | h
  · simp
  · rw [holeVec_ne h, holeVec_ne (Fin.succAbove_right_injective.ne h)]

/-- A face kills the vector of its own hole. -/
theorem holeVec_succAbove_self {A : Type} [AddCommGroup A] {n : ℕ} (i : Fin (n + 1)) (c : A) :
    (fun m => holeVec i c (i.succAbove m)) = 0 :=
  funext fun m => holeVec_ne (i.succAbove_ne m) c

namespace CappingSystem

variable {Q : Type} [Group Q] (S : CappingSystem Q)

/-- The `k`-th coordinate put in the hole `k` of one more hole, along doubling it. -/
@[reducible]
def doubleHole (C : GCx (S.G 0)) (p : ℕ) (k : Fin (p + 1)) :
    GHom (S.deg p k) ((S.holes C).K p) ((S.holes C).K (p + 1)) where
  hom :=
    { f := (holeVec k.castSucc).comp (Pi.evalAddMonoidHom (fun _ => C.X.carrier) k)
      comm := fun x => funext fun l => by
        change holeVec k.castSucc (C.X.d (x k)) l = C.X.d (holeVec k.castSucc (x k) l)
        rcases eq_or_ne l k.castSucc with rfl | h
        · simp
        · simp [holeVec_ne h] }
  equivariant g x := funext fun l => by
    change holeVec k.castSucc (C.ρ (S.keep p k g) (x k)) l =
      C.ρ (S.keep (p + 1) l (S.deg p k g)) (holeVec k.castSucc (x k) l)
    rcases eq_or_ne l k.castSucc with rfl | h
    · simp [← S.keep_deg p k]
    · simp [holeVec_ne h]

/-- The contraction by doubling. -/
def doubling (C : GCx (S.G 0)) :
    (S.holes C).TotChains.carrier →+ (S.holes C).TotChains.carrier :=
  DirectSum.toAddMonoid fun p => ((S.holes C).ladder.inc (p + 1)).comp
    (∑ k : Fin (p + 1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) • (S.doubleHole C p k).chains.f)

/-- The contraction on a generator in one hole. -/
theorem doubling_gen (C : GCx (S.G 0)) (p : ℕ) (j : ℕ) (g : Fin j → S.G p) (k : Fin (p + 1))
    (c : C.X.carrier) :
    S.doubling C ((S.holes C).ladder.inc p ((chainsLadder ((S.holes C).K p)).inc j
        (single g (holeVec k c)))) =
      (S.holes C).ladder.inc (p + 1) (((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        (chainsLadder ((S.holes C).K (p + 1))).inc j
          (single (S.deg p k ∘ g) (holeVec k.castSucc c))) := by
  rw [doubling, Ladder.inc]
  refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
  rw [AddMonoidHom.comp_apply]
  congr 1
  rw [AddMonoidHom.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k]
  · change ((-1 : ℤ) ^ ((k : ℕ) + 1)) • (S.doubleHole C p k).chains.f _ = _
    rw [chains_gen]
    simp
  · intro l _ hl
    change ((-1 : ℤ) ^ ((l : ℕ) + 1)) • (S.doubleHole C p l).chains.f _ = 0
    rw [chains_gen]
    simp [holeVec_ne hl]
  · simp

/-- The alternating sum of faces on a generator in one hole. -/
theorem holes_bdryFaces_gen (C : GCx (S.G 0)) (p : ℕ) (j : ℕ) (g : Fin j → S.G (p + 1))
    (k : Fin (p + 2)) (c : C.X.carrier) :
    ((S.holes C).bdryFaces p).f ((chainsLadder ((S.holes C).K (p + 1))).inc j
        (single g (holeVec k c))) =
      ∑ l : Fin (p + 2), ((-1 : ℤ) ^ (l : ℕ)) • (chainsLadder ((S.holes C).K p)).inc j
        (single (S.face p l ∘ g)
          (fun m => holeVec k c (l.succAbove m))) := by
  rw [CoeffSys.bdryFaces_apply]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (chains_gen _ j g _)

/-- On a generator in one hole the faces and the doublings give the identity. -/
theorem bdryFaces_doubling (C : GCx (S.G 0)) (p : ℕ) (j : ℕ) (g : Fin j → S.G (p + 1))
    (k : Fin (p + 2)) (c : C.X.carrier) :
    (S.holes C).ladder.inc (p + 1) (((S.holes C).bdryFaces (p + 1)).f
        (((-1 : ℤ) ^ ((k : ℕ) + 1)) • (chainsLadder ((S.holes C).K (p + 2))).inc j
          (single (S.deg (p + 1) k ∘ g) (holeVec k.castSucc c)))) +
      S.doubling C ((S.holes C).ladder.inc p (((S.holes C).bdryFaces p).f
        ((chainsLadder ((S.holes C).K (p + 1))).inc j (single g (holeVec k c))))) =
      (S.holes C).ladder.inc (p + 1) ((chainsLadder ((S.holes C).K (p + 1))).inc j
        (single g (holeVec k c))) := by
  rw [map_zsmul, holes_bdryFaces_gen, holes_bdryFaces_gen, map_zsmul, map_sum, map_sum, map_sum,
    Fin.sum_univ_succAbove _ k.castSucc, Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ k]
  rw [show (fun m => holeVec k.castSucc c (k.castSucc.succAbove m)) = 0 from
      holeVec_succAbove_self k.castSucc c,
    show (fun m => holeVec k c (k.succAbove m)) = 0 from holeVec_succAbove_self k c]
  simp only [Finsupp.single_zero, map_zero, smul_zero, zero_add]
  have hk : k.castSucc.succAbove k = k.succ := by simp [Fin.succAbove_of_le_castSucc]
  have h1 : (fun m => holeVec k.castSucc c (k.succ.succAbove m)) =
      holeVec k c := by
    conv_lhs => rw [show k.castSucc = k.succ.succAbove k from (Fin.succAbove_succ_self k).symm]
    exact holeVec_succAbove _ _ _
  rw [hk, h1, show (S.face (p + 1) k.succ ∘ (S.deg (p + 1) k ∘ g)) = g from
    funext fun i => DFunLike.congr_fun (S.face_deg_succ (p + 1) k) (g i)]
  simp only [map_zsmul, smul_add, smul_smul, Fin.val_succ, ← pow_add, Finset.smul_sum]
  have hone : ∀ n : ℕ, (-1 : ℤ) ^ (n + n) = 1 := fun n => by rw [← two_mul, pow_mul]; simp
  rw [hone, one_smul, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  intro t _
  rcases lt_or_ge t.castSucc k with h | h
  · obtain ⟨k', rfl⟩ : ∃ k' : Fin (p + 1), k = k'.succ :=
      ⟨k.pred (fun h0 => by simp [h0] at h), (Fin.succ_pred _ _).symm⟩
    have ht : k'.succ.castSucc.succAbove t.castSucc = t.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simpa using h)
    have ht' : k'.succ.succAbove t = t.castSucc := Fin.succAbove_of_castSucc_lt _ _ h
    have hle : t.castSucc ≤ k'.castSucc := by
      rw [Fin.le_def]; have := Fin.lt_def.1 h; simp at this ⊢; omega
    have e1 : t.castSucc.castSucc.succAbove k'.castSucc = k'.succ.castSucc := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simpa using hle), Fin.succ_castSucc]
    have e2 : t.castSucc.succAbove k' = k'.succ := Fin.succAbove_of_le_castSucc _ _ hle
    rw [ht', ht]
    have v1 : (fun m => holeVec k'.succ.castSucc c
        (t.castSucc.castSucc.succAbove m)) = holeVec k'.castSucc c := by
      rw [← e1]; exact holeVec_succAbove _ _ _
    have v2 : (fun m => holeVec k'.succ c
        (t.castSucc.succAbove m)) = holeVec k' c := by
      rw [← e2]; exact holeVec_succAbove _ _ _
    rw [v1, v2, S.doubling_gen, map_zsmul, smul_smul, ← pow_add,
      show (S.face (p + 1) t.castSucc.castSucc ∘ (S.deg (p + 1) k'.succ ∘ g)) =
        S.deg p k' ∘ (S.face p t.castSucc ∘ g) from
        funext fun i => DFunLike.congr_fun (S.face_deg_lt p t.castSucc k' hle) (g i),
      ← add_smul]
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [show (k' : ℕ) + 1 + 1 + t = ((t : ℕ) + (k' + 1)) + 1 by omega, pow_succ]
    simp
  · obtain ⟨k', rfl⟩ : ∃ k' : Fin (p + 1), k = k'.castSucc :=
      ⟨k.castLT (by have := Fin.le_def.1 h; simp at this; omega), (Fin.castSucc_castLT _ _).symm⟩
    have ht' : k'.castSucc.succAbove t = t.succ := Fin.succAbove_of_le_castSucc _ _ h
    have ht : k'.castSucc.castSucc.succAbove t.succ = t.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by
        rw [Fin.le_def]; have := Fin.le_def.1 h; simp at this ⊢; omega)
    have hlt : k'.castSucc < t.succ := by
      rw [Fin.lt_def]; have := Fin.le_def.1 h; simp at this ⊢; omega
    have e1 : t.succ.succ.succAbove k'.castSucc = k'.castSucc.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by
        rw [Fin.lt_def]; have := Fin.le_def.1 h; simp at this ⊢; omega)
    have e2 : t.succ.succAbove k' = k'.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt
    rw [ht', ht]
    have v1 : (fun m => holeVec k'.castSucc.castSucc c
        (t.succ.succ.succAbove m)) = holeVec k'.castSucc c := by
      rw [← e1]; exact holeVec_succAbove _ _ _
    have v2 : (fun m => holeVec k'.castSucc c
        (t.succ.succAbove m)) = holeVec k' c := by
      rw [← e2]; exact holeVec_succAbove _ _ _
    rw [v1, v2, S.doubling_gen, map_zsmul, smul_smul, ← pow_add,
      show (S.face (p + 1) t.succ.succ ∘ (S.deg (p + 1) k'.castSucc ∘ g)) =
        S.deg p k' ∘ (S.face p t.succ ∘ g) from
        funext fun i => DFunLike.congr_fun (S.face_deg_gt p t.succ k' hlt) (g i),
      ← add_smul]
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [show (k' : ℕ) + 1 + ((t : ℕ) + 1 + 1) = ((t : ℕ) + 1 + (k' + 1)) + 1 by omega, pow_succ]
    simp

/-- The differential of chains in one hole commutes with doubling it. -/
theorem doubling_chains_d (C : GCx (S.G 0)) (p : ℕ) (j : ℕ) (g : Fin j → S.G p) (k : Fin (p + 1))
    (c : C.X.carrier) :
    S.doubling C ((S.holes C).ladder.inc p ((Chains ((S.holes C).K p)).d
        ((chainsLadder ((S.holes C).K p)).inc j (single g (holeVec k c))))) =
      (S.holes C).ladder.inc (p + 1) (((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        (Chains ((S.holes C).K (p + 1))).d ((chainsLadder ((S.holes C).K (p + 1))).inc j
          (single (S.deg p k ∘ g) (holeVec k.castSucc c)))) := by
  rw [doubling, Ladder.inc]
  refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
  rw [AddMonoidHom.comp_apply]
  congr 1
  rw [AddMonoidHom.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k]
  · change ((-1 : ℤ) ^ ((k : ℕ) + 1)) • (S.doubleHole C p k).chains.f _ = _
    rw [(S.doubleHole C p k).chains.comm, chains_gen]
    simp
  · intro l _ hl
    change ((-1 : ℤ) ^ ((l : ℕ) + 1)) • (S.doubleHole C p l).chains.f _ = 0
    rw [(S.doubleHole C p l).chains.comm, chains_gen]
    simp [holeVec_ne hl]
  · simp

/-- **Doubling holes contracts the chains with one coefficient complex for each hole.** -/
theorem holes_acyclic (C : GCx (S.G 0)) : (S.holes C).TotChains.Acyclic := by
  refine Cx.acyclic_of_contraction (S.doubling C) fun x => ?_
  let E : (S.holes C).TotChains.carrier →+ (S.holes C).TotChains.carrier :=
    (S.holes C).TotChains.d.comp (S.doubling C) + (S.doubling C).comp (S.holes C).TotChains.d
  change E x = x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of p v =>
    refine chains_ext (E.comp ((S.holes C).ladder.inc p)) ((S.holes C).ladder.inc p)
      (fun j g w => ?_) v
    refine DFunLike.congr_fun (AddMonoidHom.functions_ext
      (g := (E.comp ((S.holes C).ladder.inc p)).comp
        (((chainsLadder ((S.holes C).K p)).inc j).comp (Finsupp.singleAddHom g)))
      (h := ((S.holes C).ladder.inc p).comp
        (((chainsLadder ((S.holes C).K p)).inc j).comp (Finsupp.singleAddHom g)))
      _ (fun k c => ?_)) w
    change (S.holes C).TotChains.d (S.doubling C ((S.holes C).ladder.inc p
        ((chainsLadder ((S.holes C).K p)).inc j (single g (holeVec k c))))) +
      S.doubling C ((S.holes C).TotChains.d ((S.holes C).ladder.inc p
        ((chainsLadder ((S.holes C).K p)).inc j (single g (holeVec k c))))) =
      (S.holes C).ladder.inc p ((chainsLadder ((S.holes C).K p)).inc j (single g (holeVec k c)))
    rw [S.doubling_gen, Ladder.tot_d_inc_succ]
    rcases p with _ | p
    · obtain rfl : k = 0 := Fin.fin_one_eq_zero k
      rw [Ladder.tot_d_inc_zero, S.doubling_chains_d, map_zsmul (((S.holes C).ladder.φ 0).f)]
      change _ + (S.holes C).ladder.inc 0 (_ • ((S.holes C).bdryFaces 0).f _) + _ = _
      rw [holes_bdryFaces_gen, Fin.sum_univ_two]
      have h1 : (fun m => holeVec (0 : Fin 1).castSucc c ((1 : Fin 2).succAbove m)) =
          holeVec 0 c := by
        rw [show (0 : Fin 1).castSucc = (1 : Fin 2).succAbove 0 by decide]
        exact holeVec_succAbove _ _ _
      rw [show (fun m => holeVec (0 : Fin 1).castSucc c ((0 : Fin 2).succAbove m)) = 0 from
          holeVec_succAbove_self _ _, h1,
        show (S.face 0 1 ∘ (S.deg 0 0 ∘ g)) = g from
        funext fun i => DFunLike.congr_fun (S.face_deg_succ 0 0) (g i)]
      simp [map_neg]
    · rw [Ladder.tot_d_inc_succ, map_add, map_zsmul, map_zsmul ((S.holes C).ladder.inc (p + 1)),
        map_zsmul (S.doubling C), map_zsmul (((S.holes C).ladder.φ (p + 1)).f)]
      erw [S.doubling_chains_d]
      refine Eq.trans ?_ (S.bdryFaces_doubling C p j g k c)
      simp only [map_zsmul, smul_smul, pow_succ (-1 : ℤ) (p + 1), mul_neg, mul_one, neg_mul,
        neg_smul]
      abel

/-- With excision, keeping the last hole is a quasi-isomorphism of total chains. -/
theorem fibreToClosed_qis (hS : S.Excision) {M : Type} [AddCommGroup M]
    (μ : Q →* AddMonoid.End M) : Cx.Qis (S.fibreToClosed μ).totChains :=
  CoeffSys.Hom.qis_of_cone_acyclic _
    (((S.keepHoles μ).totChains_qis (hS M μ)).acyclic_left (S.holes_acyclic _))

end CappingSystem

end StableMappingClass.Closing
