/-
Relative to its holes, a surface has one fundamental class, seen by keeping one hole at a time.
-/
import Canon.Lemmas.StableMappingClass.Closing.Excision.Pairing
import Canon.Lemmas.StableMappingClass.GroupHomology.SurfaceGroup

/-!
# Excision for the surface groups

The cone of filling all holes has, on homology, one copy of `ℤ` for each hole and nothing else:
the pairings of the holes, kept one at a time, are a quasi-isomorphism
(`holesEval_qis`).  Hence it is quasi-isomorphic to the product over the holes of the cone for
one hole (`holesMap_closeHom_qis`).
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp CategoryTheory Surface

variable {g p : ℕ}

/-- In degree zero the map of trivial chains is injective. -/
theorem chainMapDeg_triv_zero_injective {G H : Type} [Group G] [Group H] (f : G →* H) :
    Function.Injective (chainMapDeg f (AddMonoidHom.id ℤ) 0) := fun v w h => by
  have e : ∀ v : TrivDeg G 0, v = single default (v default) := fun v =>
    Finsupp.ext fun i => by rw [Subsingleton.elim i default, single_eq_same]
  rw [e v, e w, chainMapDeg_single, chainMapDeg_single] at h
  rw [e v, e w]
  exact congrArg _ (single_injective _ h)

/-- A function on a group evaluated on a pushed chain. -/
theorem oneEval_chainMapDeg {G H A : Type} [Group G] [Group H] [AddCommGroup A] (f : G →* H)
    (e : H → A) (v : TrivDeg G 1) :
    oneEval e (chainMapDeg f (AddMonoidHom.id ℤ) 1 v) = oneEval (fun x => e (f x)) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single h m => simp

/-! ### The free group of the holed surface -/

/-- The exponent of a generator. -/
def holedVal (t : HoledGen g p) (x : holedGroup g p) : ℤ :=
  (FreeGroup.lift (fun t' => Multiplicative.ofAdd (if t' = t then (1 : ℤ) else 0)) x).toAdd

/-- The exponent is additive. -/
theorem holedVal_mul (t : HoledGen g p) (x y : holedGroup g p) :
    holedVal t (x * y) = holedVal t x + holedVal t y := by
  simp [holedVal]

/-- The exponent on a generator. -/
theorem holedVal_of (t t' : HoledGen g p) :
    holedVal t (FreeGroup.of t') = if t = t' then 1 else 0 := by
  simp [holedVal, eq_comm]

/-- The exponents of the handles come from the closed surface. -/
theorem holedVal_inl (s : Fin g ⊕ Fin g) (x : holedGroup g p) :
    holedVal (Sum.inl s) x = handleVal s (closeHom g p x) := by
  refine congrArg (fun f : holedGroup g p →* Multiplicative ℤ => (f x).toAdd)
    (?_ : _ = (handleExp s).comp (closeHom g p))
  refine FreeGroup.ext_hom _ _ ?_
  rintro (t | j)
  · refine Multiplicative.toAdd.injective ?_
    simp
  · rw [MonoidHom.comp_apply, ← circle_castSucc, closeHom_circle, map_one]
    simp

/-- The image in degree one of a chain of one element. -/
theorem chainMapDeg_oneChain {G H : Type} [Group G] [Group H] (f : G →* H) (x : G) :
    chainMapDeg f (AddMonoidHom.id ℤ) 1 (oneChain x) = oneChain (f x) :=
  chainMapDeg_single _ _ _ _ _

/-- A cycle of the holed surface that dies in the closed one is a combination of loops of holes
up to a boundary. -/
theorem exists_loops_of_fill {a : Chains (trivCx (holedGroup g p))}
    (ha : (Chains (trivCx _)).d a = 0) {b : Chains (trivCx (surfaceGroup g))}
    (hab : (trivMap (closeHom g p)).chains.f a + (Chains (trivCx _)).d b = 0) :
    ∃ (n : Fin p → ℤ) (W : Chains (trivCx (holedGroup g p))),
      a = (∑ j, n j • (chainsLadder (trivCx _)).inc 1 (oneChain (circle g p j.castSucc))) +
        (Chains (trivCx _)).d W := by
  classical
  have h0 : a 0 = 0 := by
    refine chainMapDeg_triv_zero_injective (closeHom g p) ?_
    have h := congrArg (fun x : Chains (trivCx (surfaceGroup g)) => x 0) hab
    dsimp only at h
    rw [DirectSum.add_apply, trivMap_chains_apply, trivChains_d_apply, bdry_triv_zero,
      add_zero] at h
    rw [map_zero]
    exact h
  have h1 : ∀ s, oneEval (holedVal (Sum.inl s)) (a 1) = 0 := fun s => by
    have h := congrArg (fun x : Chains (trivCx (surfaceGroup g)) => oneEval (handleVal s) (x 1)) hab
    dsimp only at h
    rw [DirectSum.add_apply, trivMap_chains_apply, trivChains_d_apply, map_add,
      oneEval_bdry _ (handleVal_mul s), add_zero, oneEval_chainMapDeg] at h
    rw [show holedVal (Sum.inl s) = fun x => handleVal s (closeHom g p x) from
      funext (holedVal_inl s)]
    exact h.trans (map_zero _)
  let n : Fin p → ℤ := fun j => oneEval (holedVal (Sum.inr j)) (a 1)
  obtain ⟨W, hW⟩ := Ladder.exists_d_eq (chainsLadder (trivCx (holedGroup g p))) trivCx_level_d
    (a - ∑ j, n j • (chainsLadder (trivCx _)).inc 1 (oneChain (circle g p j.castSucc))) fun k => by
      rcases k with _ | _ | k
      · refine ⟨0, ?_⟩
        rw [map_zero]
        simp [Ladder.inc, DirectSum.sum_apply, DirectSum.of_eq_of_ne, h0, ← map_zsmul]
      · obtain ⟨w, hw⟩ := exists_bdry_eq_sub (FreeGroup.of : HoledGen g p → holedGroup g p)
          (FreeGroup.closure_range_of _) holedVal holedVal_mul holedVal_of (a 1)
        refine ⟨w, hw.trans ?_⟩
        rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun s _ => by rw [h1 s, zero_smul],
          zero_add, DirectSum.sub_apply, DirectSum.sum_apply]
        simp [Ladder.inc, n, ← map_zsmul]
      · obtain ⟨w, hw⟩ := exists_bdry_eq_of_isZero (n := k + 1)
          (isZero_groupHomology_freeGroup ℤ (MulEquiv.refl (holedGroup g p)) (by omega))
          (a (k + 2)) (by rw [← trivChains_d_apply, ha]; rfl)
        refine ⟨w, hw.trans ?_⟩
        simp [Ladder.inc, DirectSum.sum_apply, DirectSum.of_eq_of_ne, ← map_zsmul]
  exact ⟨n, W, by rw [hW, add_sub_cancel]⟩

/-! ### The closed surface group -/

/-- **The cocycle detects the second homology.** -/
theorem exists_bdry_eq_of_cupEval {v : TrivDeg (surfaceGroup (g + 1)) 2}
    (hv : bdry (trivCx _) 1 v = 0) (hc : cupEval g v = 0) :
    ∃ w, bdry (trivCx _) 2 w = v := by
  classical
  let S := (groupHomology.inhomogeneousChains (Rep.trivial ℤ (surfaceGroup (g + 1)) ℤ)).sc' 3 2 1
  have hf : ∀ w : TrivDeg (surfaceGroup (g + 1)) 3, S.f.hom w = bdry (trivCx _) 2 w :=
    inhomogeneousChains_d_triv 2
  have hg : ∀ w : TrivDeg (surfaceGroup (g + 1)) 2, S.g.hom w = bdry (trivCx _) 1 w :=
    inhomogeneousChains_d_triv 1
  obtain ⟨e⟩ := nonempty_secondHomology_surfaceGroup (g := g + 1) ℤ (by omega)
    (MulEquiv.refl _)
  let ι : groupHomology (Rep.trivial ℤ (surfaceGroup (g + 1)) ℤ) 2 ≅ _ :=
    HomologicalComplex.homologyIsoSc' _ 3 2 1 (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  let q : (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[ℤ] ℤ :=
    ι.toLinearEquiv.symm ≪≫ₗ e
  let χ : (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) →ₗ[ℤ] ℤ :=
    Submodule.liftQ _ ((cupEval g).toIntLinearMap ∘ₗ (LinearMap.ker S.g.hom).subtype) <| by
      rintro _ ⟨w, rfl⟩
      exact (congrArg (cupEval g) (hf w)).trans (cupEval_bdry w)
  obtain ⟨w, hw⟩ := exists_bdry_eq_sub (FreeGroup.of : HoledGen (g + 1) 0 → holedGroup (g + 1) 0)
    (FreeGroup.closure_range_of _) holedVal holedVal_mul holedVal_of
    (oneChain (circle (g + 1) 0 (Fin.last 0)))
  rw [Finset.sum_eq_zero fun t _ => by
    rcases t with s | j
    · rw [oneEval_oneChain, holedVal_inl, closeHom_circle]
      simp [handleVal]
    · exact j.elim0, sub_zero] at hw
  let z : TrivDeg (surfaceGroup (g + 1)) 2 :=
    chainMapDeg (closeHom (g + 1) 0) (AddMonoidHom.id ℤ) 2 w - single (Fin.cons 1 fun _ => 1) 1
  have hz : bdry (trivCx _) 1 z = 0 := by
    have h1 := chainMapDeg_bdry (closeHom (g + 1) 0) (trivCx _) (trivCx _) (AddMonoidHom.id ℤ)
      (fun _ _ => rfl) 1 w
    rw [hw, chainMapDeg_oneChain, closeHom_circle] at h1
    rw [map_sub]
    erw [← h1, bdry_pair]
    simp
  have hzc : cupEval g z = 1 := by
    have h1 := oneEval_pairing_bdry w
    rw [hw, oneEval_oneChain, pairing_circle] at h1
    rw [map_sub, show cupEval g (single (Fin.cons 1 fun _ => 1) 1) = 0 by simp [handleVal]]
    omega
  have hχ : Function.Surjective (χ ∘ₗ q.symm.toLinearMap) := fun m => by
    let z' : LinearMap.ker S.g.hom := ⟨z, LinearMap.mem_ker.2 ((hg z).trans hz)⟩
    refine ⟨m • q (Submodule.Quotient.mk z'), ?_⟩
    rw [map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (congrArg (m • ·) hzc).trans (smul_eq_mul m 1 |>.trans (mul_one m))
  have hinj := OrzechProperty.injective_of_surjective_endomorphism (χ ∘ₗ q.symm.toLinearMap) hχ
  let v' : LinearMap.ker S.g.hom := ⟨v, LinearMap.mem_ker.2 ((hg v).trans hv)⟩
  have h0 : q (Submodule.Quotient.mk v') = 0 := hinj (by
    rw [map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hc)
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 (q.map_eq_zero_iff.1 h0)
  exact ⟨u, (hf u).symm.trans (congrArg Subtype.val hu)⟩

/-- A cycle of the closed surface group invisible to the cocycle comes from the holed surface
up to a boundary. -/
theorem exists_fill_eq_of_cupEval {b : Chains (trivCx (surfaceGroup (g + 1)))}
    (hb : (Chains (trivCx _)).d b = 0) (hc : cupEval g (b 2) = 0) :
    ∃ (A : Chains (trivCx (holedGroup (g + 1) p))) (W : Chains (trivCx (surfaceGroup (g + 1)))),
      (Chains (trivCx _)).d A = 0 ∧
        b = (trivMap (closeHom (g + 1) p)).chains.f A + (Chains (trivCx _)).d W := by
  classical
  let e : Fin (g + 1) ⊕ Fin (g + 1) → ℤ := fun s => oneEval (handleVal s) (b 1)
  let A : Chains (trivCx (holedGroup (g + 1) p)) :=
    (chainsLadder (trivCx (holedGroup (g + 1) p))).inc 0 (single default (b 0 default)) +
      ∑ s, e s • (chainsLadder (trivCx (holedGroup (g + 1) p))).inc 1
        (oneChain (FreeGroup.of (Sum.inl s)))
  have hfA : (trivMap (closeHom (g + 1) p)).chains.f A =
      (chainsLadder (trivCx (surfaceGroup (g + 1)))).inc 0 (single default (b 0 default)) +
        ∑ s, e s • (chainsLadder (trivCx (surfaceGroup (g + 1)))).inc 1
          (oneChain (PresentedGroup.of s)) := by
    simp only [A, map_add, map_sum, map_zsmul]
    refine congrArg₂ (· + ·) ((Ladder.Hom.tot_inc _ _ _).trans (congrArg _ ?_))
      (Finset.sum_congr rfl fun s _ => congrArg (e s • ·)
        ((Ladder.Hom.tot_inc _ _ _).trans (congrArg _ ?_)))
    · exact (chainMapDeg_single _ _ _ _ _).trans (congrArg₂ single (Subsingleton.elim _ _) rfl)
    · exact (chainMapDeg_oneChain _ _).trans (congrArg _ (closeHom_handle s))
  refine ⟨A, ?_⟩
  obtain ⟨W, hW⟩ := Ladder.exists_d_eq (chainsLadder (trivCx (surfaceGroup (g + 1))))
    trivCx_level_d (b - (trivMap (closeHom (g + 1) p)).chains.f A) fun k => by
      rcases k with _ | _ | _ | k
      · refine ⟨0, ?_⟩
        rw [map_zero, hfA]
        have h : single default (b 0 default) = b 0 := Finsupp.ext fun i => by
          rw [Subsingleton.elim i default, single_eq_same]
        simpa [Ladder.inc, DirectSum.sum_apply, ← map_zsmul, DirectSum.of_eq_of_ne] using
          (sub_eq_zero.2 h.symm).symm
      · obtain ⟨w, hw⟩ := exists_bdry_eq_sub (PresentedGroup.of (rels := {surfaceRelator (g + 1)}))
          (PresentedGroup.closure_range_of _) handleVal handleVal_mul
          (fun i j => by simp [handleVal, eq_comm]) (b 1)
        refine ⟨w, hw.trans ?_⟩
        rw [hfA]
        simp [e, Ladder.inc, DirectSum.sum_apply, ← map_zsmul, DirectSum.of_eq_of_ne]
      · obtain ⟨w, hw⟩ := exists_bdry_eq_of_cupEval (v := b 2)
          (by rw [← trivChains_d_apply, hb]; rfl) hc
        refine ⟨w, hw.trans ?_⟩
        rw [hfA]
        simp [Ladder.inc, DirectSum.sum_apply, ← map_zsmul, DirectSum.of_eq_of_ne]
      · obtain ⟨w, hw⟩ := exists_bdry_eq_of_isZero (n := k + 2)
          (isZero_groupHomology_surfaceGroup (g := g + 1) ℤ (by omega) (MulEquiv.refl _) _
            (by omega))
          (b (k + 3)) (by rw [← trivChains_d_apply, hb]; rfl)
        refine ⟨w, hw.trans ?_⟩
        rw [hfA]
        simp [Ladder.inc, DirectSum.sum_apply, ← map_zsmul, DirectSum.of_eq_of_ne]
  refine ⟨W, ?_, by rw [hW, add_sub_cancel]⟩
  refine DFinsupp.ext fun k => ?_
  rw [trivChains_d_apply]
  rcases k with _ | k
  · exact bdry_triv_zero _
  · simp [A, Ladder.inc, DirectSum.sum_apply, ← map_zsmul, DirectSum.of_eq_of_ne]

/-! ### Excision -/

/-- Keeping one hole commutes with filling all. -/
theorem trivMap_closeHom_keep (k : Fin (p + 1)) (x : Chains (trivCx (holedGroup g p))) :
    (trivMap (closeHom g 0)).chains.f ((trivMap (holedMap g (keepMap p k))).chains.f x) =
      (trivMap (closeHom g p)).chains.f x :=
  chains_triangle _ _ _ (MonoidHom.ext (closeHom_holedMap (keepMap p k))) (fun _ => rfl) x

/-- The functional at each hole of the cone of filling all holes. -/
def holesEval (g p : ℕ) :
    Cx.Hom (Cx.cone (trivMap (closeHom (g + 1) p)).chains)
      (Cx.pi fun _ : Fin (p + 1) => Cx.ofGroup ℤ) :=
  (Cx.piMap fun _ => coneEval g).comp (Cx.holesMap (trivMap (closeHom (g + 1) p)).chains
    (trivMap (closeHom (g + 1) 0)).chains
    (fun k => (trivMap (holedMap (g + 1) (keepMap p k))).chains) trivMap_closeHom_keep)

/-- The value of the functional. -/
theorem holesEval_apply (a : Chains (trivCx (holedGroup (g + 1) p)))
    (b : Chains (trivCx (surfaceGroup (g + 1)))) (k : Fin (p + 1)) :
    (holesEval g p).f (a, b) k =
      oneEval (fun x => pairing g (holedMap (g + 1) (keepMap p k) x)) (a 1) - cupEval g (b 2) :=
  (coneEval_apply _ _).trans (congrArg (· - _) (oneEval_chainMapDeg _ _ _))

/-- Keeping a hole sends its loop to the loop and the others to one. -/
theorem holedMap_keepMap_circle (j k : Fin (p + 1)) :
    holedMap g (keepMap p k) (circle g p j) = if j = k then circle g 0 (Fin.last 0) else 1 := by
  rw [holedMap_circle]
  split_ifs with h
  · have hf : fibre (keepMap p k) j = [Fin.last 0] :=
      (pairwise_fibre _ _).eq_of_mem_iff (List.pairwise_singleton _ _) fun x => by
        rw [Fin.fin_one_eq_zero x]
        simp [keepMap, h]
    simp [fibreProd, hf]
  · refine List.prod_eq_one fun z hz => ?_
    obtain ⟨x, hx, -⟩ := List.mem_map.1 hz
    simp [keepMap, Ne.symm h] at hx

/-- The class of the loop of the hole `j`, capped in the closed surface. -/
def holeClass (g p : ℕ) (j : Fin (p + 1)) :
    Cx.cone (trivMap (closeHom (g + 1) p)).chains :=
  ((chainsLadder (trivCx _)).inc 1 (oneChain (circle (g + 1) p j)),
    -(chainsLadder (trivCx _)).inc 2 (single (Fin.cons 1 fun _ => 1) 1))

/-- The class is a cycle. -/
theorem holeClass_cycle (j : Fin (p + 1)) :
    (Cx.cone (trivMap (closeHom (g + 1) p)).chains).d (holeClass g p j) = 0 := by
  have h1 : (Chains (trivCx (holedGroup (g + 1) p))).d ((chainsLadder (trivCx _)).inc 1
      (oneChain (circle (g + 1) p j))) = 0 := by
    refine (Ladder.tot_d_inc_succ _ 0 _).trans ?_
    rw [trivCx_level_d, smul_zero, map_zero, zero_add]
    erw [bdry_triv_zero]
    exact map_zero _
  have h2 : (trivMap (closeHom (g + 1) p)).chains.f ((chainsLadder (trivCx _)).inc 1
      (oneChain (circle (g + 1) p j))) = (chainsLadder (trivCx _)).inc 1 (oneChain 1) :=
    (Ladder.Hom.tot_inc _ _ _).trans (congrArg _
      ((chainMapDeg_oneChain _ _).trans (congrArg _ (closeHom_circle j))))
  have h3 : (Chains (trivCx (surfaceGroup (g + 1)))).d ((chainsLadder (trivCx _)).inc 2
      (single (Fin.cons 1 fun _ => 1) 1)) = (chainsLadder (trivCx _)).inc 1 (oneChain 1) := by
    refine (Ladder.tot_d_inc_succ _ 1 _).trans ?_
    rw [trivCx_level_d, smul_zero, map_zero, zero_add]
    refine congrArg _ ((bdry_pair _ _ _).trans ?_)
    simp
  refine (Cx.cone_d _ _ _).trans ?_
  rw [h1, h2, map_neg, h3, neg_zero, add_neg_cancel]
  rfl

/-- The functional on the class of a hole. -/
theorem holesEval_holeClass (j k : Fin (p + 1)) :
    (holesEval g p).f (holeClass g p j) k = if j = k then -1 else 0 := by
  rw [holeClass, holesEval_apply, DFinsupp.neg_apply, map_neg]
  simp only [Ladder.inc, DirectSum.of_eq_same]
  rw [oneEval_oneChain, holedMap_keepMap_circle]
  erw [cupEval_single]
  split_ifs with h
  · simpa [handleVal] using pairing_circle
  · simp [pairing, handleVal]

/-- **The pairings of the holes compute the cone of filling all holes.** -/
theorem holesEval_qis (g p : ℕ) : Cx.Qis (holesEval g p) := by
  classical
  refine Cx.Qis.mk ?_ fun n _ => ?_
  · intro x hx n hn
    obtain ⟨a, b⟩ := x
    have hx0 : (holesEval g p).f (a, b) = 0 := hn.symm
    have ha : (Chains (trivCx _)).d a = 0 := neg_eq_zero.1 (congrArg Prod.fst hx)
    obtain ⟨n, W, hW⟩ := exists_loops_of_fill ha (congrArg Prod.snd hx)
    let C := Cx.cone (trivMap (closeHom (g + 1) p)).chains
    let z : C := ∑ j : Fin p, n j • holeClass g p j.castSucc
    let y : C := (a, b) - C.d (-W, 0) - z
    have hy : C.d y = 0 := by
      have hz : C.d z = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, holeClass_cycle, smul_zero]
      rw [map_sub, map_sub, C.d_d, hz, sub_zero, sub_zero]
      exact hx
    have hy1 : y.1 = 0 := by
      change a - -(Chains (trivCx _)).d (-W) - z.1 = 0
      rw [map_neg, neg_neg, hW, add_sub_cancel_right, sub_eq_zero]
      exact (map_sum (AddMonoidHom.fst (Chains (trivCx (holedGroup (g + 1) p))).carrier
        (Chains (trivCx (surfaceGroup (g + 1)))).carrier)
        (fun j => n j • holeClass g p j.castSucc) Finset.univ).symm
    have hye : ∀ k, (holesEval g p).f y k = -∑ j : Fin p,
        n j * (if j.castSucc = k then -1 else 0) := fun k => by
      have h0 : (holesEval g p).f (C.d (-W, 0)) = 0 := ((holesEval g p).comm _).trans rfl
      simp only [y, z, map_sub, map_sum, map_zsmul, h0]
      rw [hx0]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, sub_zero]
      refine (zero_sub _).trans (congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_))
      rw [smul_eq_mul, holesEval_holeClass]
    have hyc : ∀ k, (holesEval g p).f y k = -cupEval g (y.2 2) := fun k => by
      rw [show y = ((0 : Chains (trivCx (holedGroup (g + 1) p))), y.2) from Prod.ext hy1 rfl,
        holesEval_apply]
      simp
    have hc : cupEval g (y.2 2) = 0 := by
      have h := (hyc (Fin.last p)).symm.trans (hye (Fin.last p))
      simpa [(Fin.castSucc_lt_last _).ne] using h
    have hn0 : ∀ j, n j = 0 := fun j => by
      have h := (hye j.castSucc).symm.trans (hyc j.castSucc)
      simpa [hc, Fin.castSucc_inj, Finset.sum_ite_eq'] using h
    obtain ⟨A, V, hA, hV⟩ := exists_fill_eq_of_cupEval (p := p) (b := y.2)
      (by
        have h := congrArg Prod.snd hy
        simpa [C, hy1] using h) hc
    refine ⟨(-W, 0) + (A, V), ?_⟩
    have hAV : C.d (A, V) = y := Prod.ext (by simp [C, hA, hy1]) (by simp [C, hV])
    rw [map_add, hAV]
    simp only [y, z, hn0, zero_smul, Finset.sum_const_zero, sub_zero]
    abel
  · refine ⟨∑ j, (-n j) • holeClass g p j, ?_, 0, funext fun k => ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, holeClass_cycle, smul_zero]
    · rw [map_zero, add_zero, map_sum, Finset.sum_apply]
      refine ((Finset.sum_congr rfl fun j _ => ?_).trans
        (Finset.sum_ite_eq' Finset.univ k n)).trans (if_pos (Finset.mem_univ k))
      rw [map_zsmul, Pi.smul_apply, holesEval_holeClass, smul_eq_mul]
      split_ifs <;> simp

/-- The functional of one hole is a quasi-isomorphism. -/
theorem coneEval_qis (g : ℕ) : Cx.Qis (coneEval g) := by
  let ev : Cx.Hom (Cx.pi fun _ : Fin 1 => Cx.ofGroup ℤ) (Cx.ofGroup ℤ) :=
    ⟨Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0, fun _ => rfl⟩
  have hev : Cx.Qis ev := Cx.Qis.of_bijective ⟨fun a b h => funext fun i => by
    rw [Fin.fin_one_eq_zero i]; exact h, fun n => ⟨fun _ => n, rfl⟩⟩
  have h := hev.comp (holesEval_qis g 0)
  convert h using 1
  refine Cx.Hom.ext (AddMonoidHom.ext fun x => ?_)
  obtain ⟨a, b⟩ := x
  refine (coneEval_apply a b).trans (Eq.trans ?_ (holesEval_apply a b 0).symm)
  have hid : keepMap 0 0 = OrderHom.id := OrderHom.ext _ _ (funext fun x => by
    rw [Fin.fin_one_eq_zero x]; rfl)
  rw [hid, holedMap_id]
  rfl

/-- **Excision for the surface groups**: filling all holes against keeping one hole at a time. -/
theorem holesMap_closeHom_qis (g p : ℕ) :
    Cx.Qis (Cx.holesMap (trivMap (closeHom (g + 1) p)).chains
      (trivMap (closeHom (g + 1) 0)).chains
      (fun k => (trivMap (holedMap (g + 1) (keepMap p k))).chains) trivMap_closeHom_keep) :=
  Cx.Qis.of_comp_left (Cx.Qis.pi fun _ => coneEval_qis g) (holesEval_qis g p)

end StableMappingClass.Closing
