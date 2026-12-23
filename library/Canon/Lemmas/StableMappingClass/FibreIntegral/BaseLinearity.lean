import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence
import Canon.Lemmas.StableMappingClass.GroupHomology.ProjectionFormula
import Canon.GroupCohomology.TrivialCup
import Canon.Lemmas.EilenbergMacLane.Comparison
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Integration along the fibre and classes of the base

For a transfer of `p : E →* G`, integration along the fibre kills the classes pulled back from
`G` and is linear over the cohomology of `G`: the integral of `p^* b ∪ a` is `b ∪` the integral
of `a`.  No hypothesis on `p` is needed.  The cap of a chain with a cocycle `a`, the cocycle on
the last entries and `p` on the first, is a map of complexes to the bar complex of `G`, where
two maps of complexes out of the bar complex with equal augmentations are homotopic.

## Main definitions

* `StableMappingClass.capBack`: the cap with a cochain on the last entries.

## Main results

* `StableMappingClass.IsTransfer.π_eval_eq_zero_of_map`: pull-backs integrate to zero.
* `StableMappingClass.IsTransfer.π_eval_trivialCup`: the projection formula.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology

noncomputable section

namespace StableMappingClass

variable {k : Type u} [CommRing k] {E G : Type u} [Group E] [Group G] (p : E →* G)

/-- The cap with a cochain on the last `i` entries, to the bar complex of `G`. -/
def capBack {i n N : ℕ} (h : n + i = N) (u : (Fin i → E) → k) :
    Rep.free k G (Fin N → E) ⟶ Rep.free k G (Fin n → G) :=
  Rep.freeLift k G _ fun x => single (fun l : Fin n => p (x ⟨l, by omega⟩))
    (.single 1 (u fun s => x ⟨n + s, by omega⟩))

/-- The cap on a generator times a group element. -/
theorem capBack_single {i n N : ℕ} (h : n + i = N) (u : (Fin i → E) → k) (x : Fin N → E) (γ : G)
    (r : k) : (capBack p h u).hom (single x (.single γ r)) =
      single (fun l : Fin n => p (x ⟨l, by omega⟩))
        (.single γ (r * u fun s => x ⟨n + s, by omega⟩)) := by
  rw [capBack, freeLift_hom_single]
  simp

/-- The values of a pull-back along the cap are a product of cochains. -/
theorem pullCochain_comp_capBack {α : Type u} {i n N : ℕ} (h : n + i = N)
    (φ : Rep.free k G α ⟶ Rep.free k G (Fin N → E)) (u : (Fin i → E) → k)
    (v : (Fin n → G) → k) :
    pullCochain (φ ≫ capBack p h u) v =
      pullCochain φ (TrivialCup.mulAt h (fun x => v (p ∘ x)) u) := by
  funext g
  change evalChain v ((capBack p h u).hom (φ.hom (single g (.single 1 1)))) = _
  rw [evalChain_hom]
  refine congrFun (congrArg DFunLike.coe (congrArg evalChain (funext fun x => ?_))) _
  rw [capBack_single, evalChain_single, one_mul, mul_comm]
  rfl

/-- **The cap with a cocycle is a map of complexes.** -/
theorem capBack_comm {i n N : ℕ} (h : n + i = N) (h' : n + 1 + i = N + 1) {u : (Fin i → E) → k}
    (hu : inhomogeneousCochains.d (Rep.trivial k E k) i u = 0) :
    capBack p h' u ≫ barComplex.d k G n = inducedBarD k p N ≫ capBack p h u := by
  refine free_ext k G _ _ _ fun x => ?_
  refine (congrArg (barComplex.d k G n).hom (capBack_single p h' u x 1 1)).trans ?_
  refine Eq.trans ?_ (congrArg (capBack p h u).hom (inducedBarD_single k p N x 1 1)).symm
  rw [← inducedBarD_id, inducedBarD_single, MonoidHom.id_apply, map_add, map_sum, capBack_single]
  simp only [one_mul]
  subst h
  erw [Fin.sum_univ_castSucc (n := n), Fin.sum_univ_add (a := n) (b := i + 1)]
  let y : Fin (i + 1) → E := fun s => x ⟨n + s, by omega⟩
  have hback : (fun s : Fin i => x ⟨n + 1 + s, by omega⟩) = fun s => y s.succ := by
    funext s; exact congrArg x (Fin.ext (by simp; omega))
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) ?_)
  · refine congrArg₂ single rfl (congrArg₂ MonoidAlgebra.single rfl ?_)
    rw [hback]
    exact congrArg u (funext fun s => congrArg x (Fin.ext (by simp; omega)))
  · refine Eq.trans ?_ (capBack_single p rfl u _ 1 _).symm
    rw [hback]
    refine congrArg₂ single ?_ (congrArg₂ MonoidAlgebra.single rfl ?_)
    · funext r
      simp only [Fin.contractNth, Fin.val_castAdd, Fin.val_castSucc]
      split_ifs <;> simp [map_mul]
    · rw [mul_comm]
      refine congrArg₂ (· * ·) rfl (congrArg u (funext fun s => ?_))
      simp only [Fin.contractNth, Fin.val_castAdd,
        if_neg (by omega : ¬ n + (s : ℕ) < (l : ℕ)),
        if_neg (by omega : ¬ n + (s : ℕ) = (l : ℕ))]
      exact congrArg x (Fin.ext (by simp; omega))
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun m _ => capBack_single p rfl u _ 1 _).symm
    have hu' := congrFun hu y
    rw [inhomogeneousCochains.d_hom_apply] at hu'
    change u (fun s => y s.succ) +
      ∑ m : Fin (i + 1), (-1 : k) ^ ((m : ℕ) + 1) * u (m.contractNth (· * ·) y) = 0 at hu'
    have hs : ∀ c : Fin (i + 1) → k, ∑ m, MonoidAlgebra.single (1 : G) (c m) =
        MonoidAlgebra.single 1 (∑ m, c m) := fun c =>
      (map_sum (MonoidAlgebra.singleAddHom (1 : G)) c _).symm
    have hm : ∀ m : Fin (i + 1), single (fun r : Fin n => p ((Fin.natAdd n m).contractNth
          (α := E) (· * ·) x ⟨r, Nat.lt_add_right i r.isLt⟩))
        (MonoidAlgebra.single (1 : G) ((-1 : k) ^ ((Fin.natAdd n m : ℕ) + 1) *
          u fun s => (Fin.natAdd n m).contractNth (α := E) (· * ·) x
            ⟨n + s, Nat.add_lt_add_left s.isLt n⟩)) =
        single (fun r : Fin n => p (x ⟨r, by omega⟩))
          (MonoidAlgebra.single 1 ((-1) ^ n * ((-1) ^ ((m : ℕ) + 1) *
            u (m.contractNth (· * ·) y)))) := fun m => by
      refine congrArg₂ single (funext fun r => congrArg p ?_)
        (congrArg₂ MonoidAlgebra.single rfl ?_)
      · simp [Fin.contractNth, if_pos (show (r : ℕ) < n + m by omega)]
      · rw [Fin.val_natAdd, add_assoc, pow_add, mul_assoc]
        refine congrArg (fun z => (-1 : k) ^ n * ((-1 : k) ^ ((m : ℕ) + 1) * u z))
          (funext fun s => ?_)
        simp only [Fin.contractNth, Fin.val_natAdd, add_lt_add_iff_left, add_right_inj, y]
        split_ifs <;> rfl
    refine Eq.trans ?_ (Finset.sum_congr rfl fun m _ => hm m).symm
    rw [← Finsupp.single_finsetSum, hs,
      ← Finset.mul_sum, eq_neg_of_add_eq_zero_right hu', hback]
    refine congrArg₂ single (funext fun r => ?_) (congrArg₂ MonoidAlgebra.single rfl ?_)
    · simp [Fin.contractNth]
    · rw [Fin.val_last]; ring

variable {p} {T : ∀ n : ℕ, (Fin n → G) → FibreChain k G E (n + 2)}

/-- A transfer followed by a cap with a cocycle is a map of complexes. -/
theorem IsTransfer.transferHom_capBack_comm (hT : IsTransfer p T) {i n N : ℕ}
    (h : n + i = N + 2) (h' : n + 1 + i = N + 1 + 2) {u : (Fin i → E) → k}
    (hu : inhomogeneousCochains.d (Rep.trivial k E k) i u = 0) :
    (transferHom T (N + 1) ≫ capBack p h' u) ≫ barComplex.d k G n =
      barComplex.d k G N ≫ transferHom T N ≫ capBack p h u := by
  rw [Category.assoc]
  erw [capBack_comm p h h' hu]
  rw [← Category.assoc]
  erw [hT.transferHom_comm N]
  rw [Category.assoc]

/-- The values of a cocycle of the base, pulled back and multiplied, on a transfer. -/
theorem pullCochain_transferHom_capBack {i n N : ℕ} (h : n + i = N + 2) (u : (Fin i → E) → k)
    (v : (Fin n → G) → k) :
    pullCochain (transferHom T N ≫ capBack p h u) v =
      fun g => chainEval (TrivialCup.mulAt h (fun x => v (p ∘ x)) u) (T N g) := by
  rw [pullCochain_comp_capBack, pullCochain_transferHom]

/-- Cocycles of one class have integrals of one class. -/
theorem IsTransfer.π_eq_of_π_eq (hT : IsTransfer p T) {n : ℕ}
    {f f' : cocycles (Rep.trivial k E k) (n + 2)}
    (hf : π (Rep.trivial k E k) (n + 2) f = π (Rep.trivial k E k) (n + 2) f')
    {w w' : cocycles (Rep.trivial k G k) n}
    (hw : ∀ g, iCocycles (Rep.trivial k G k) n w g =
      chainEval (iCocycles (Rep.trivial k E k) (n + 2) f) (T n g))
    (hw' : ∀ g, iCocycles (Rep.trivial k G k) n w' g =
      chainEval (iCocycles (Rep.trivial k E k) (n + 2) f') (T n g)) :
    π (Rep.trivial k G k) n w = π (Rep.trivial k G k) n w' :=
  IsTransferIntegral.unique ⟨hT, f, w, hf, rfl, hw⟩ ⟨hT, f', w', rfl, rfl, hw'⟩

/-- The values of a pulled back cocycle. -/
theorem iCocycles_cocyclesMap {n : ℕ} (v : cocycles (Rep.trivial k G k) n) :
    iCocycles (Rep.trivial k E k) n
        (cocyclesMap (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _) n v) =
      fun x => iCocycles (Rep.trivial k G k) n v (p ∘ x) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _)) n) v

/-- The pull-back of a class of the base is represented by the pulled back cochain. -/
theorem π_eq_map_of_iCocycles {n : ℕ} (v : cocycles (Rep.trivial k G k) n)
    {f : cocycles (Rep.trivial k E k) n}
    (hf : iCocycles (Rep.trivial k E k) n f = fun x => iCocycles (Rep.trivial k G k) n v (p ∘ x)) :
    π (Rep.trivial k E k) n f = groupCohomology.map (A := Rep.trivial k G k)
      (B := Rep.trivial k E k) p (𝟙 _) n (π (Rep.trivial k G k) n v) := by
  rw [show f = cocyclesMap (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _) n v from
    (ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance
      (hf.trans (iCocycles_cocyclesMap (p := p) v).symm)]
  exact (ConcreteCategory.congr_hom
    (π_map (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _) n) v).symm

/-- A transfer followed by pushing forward to the bar complex of `G` is null homotopic. -/
theorem IsTransfer.π_eval_eq_zero (hT : IsTransfer p T) {n : ℕ}
    (v : cocycles (Rep.trivial k G k) (n + 2)) {w : cocycles (Rep.trivial k G k) n}
    (hw : ∀ g, iCocycles (Rep.trivial k G k) n w g =
      chainEval (fun x => iCocycles (Rep.trivial k G k) (n + 2) v (p ∘ x)) (T n g)) :
    π (Rep.trivial k G k) n w = 0 := by
  let one : (Fin 0 → E) → k := fun _ => 1
  let F : ∀ m, Rep.free k G (Fin m → G) ⟶ Rep.free k G (Fin (m + 2) → G) := fun m =>
    transferHom T m ≫ capBack p (show m + 2 + 0 = m + 2 from rfl) one
  have hF : ∀ m, F (m + 1) ≫ barComplex.d k G (m + 2) = barComplex.d k G m ≫ F m := fun m =>
    hT.transferHom_capBack_comm _ _ (TrivialCup.d_const k E 1)
  have hzero : transferHom T 0 ≫ inducedBarD k p 1 = 0 := free_ext k G _ _ _ fun g =>
    (congrArg (inducedBarD k p 1).hom (transferHom_gen T g)).trans (by
      rw [← toInduced_fibreBoundary, hT.1 g, map_zero]; rfl)
  have h0 : F 0 ≫ inducedBarD k (MonoidHom.id G) 1 = 0 := by
    rw [inducedBarD_id, Category.assoc]
    erw [capBack_comm p (rfl : 1 + 0 = 1) (rfl : 1 + 1 + 0 = 1 + 1) (TrivialCup.d_const k E 1)]
    rw [← Category.assoc]
    erw [hzero, Limits.zero_comp]
  obtain ⟨h, hh₀, hs⟩ := exists_shiftedLift_homotopy (P := fun m => Rep.free k G (Fin m → G))
    (C := fun m => Rep.free k G (Fin (m + 2) → G)) (fun m => barComplex.d k G m)
    (fun m => inducedBarD k (MonoidHom.id G) (m + 2))
    (fun m => inducedBarD_comp k (MonoidHom.id G) m)
    (fun m => inducedBarD_comp k (MonoidHom.id G) (m + 2)) (fun m => exact_barD (m + 2)) F 0
    hF (fun m => by simp)
    ⟨(exact_barD 1).liftFromProjective (F 0) h0,
      ((exact_barD 1).liftFromProjective_comp _ _).trans (sub_zero _).symm⟩
  have hFw : iCocycles (Rep.trivial k G k) n w =
      pullCochain (F n) (iCocycles (Rep.trivial k G k) (n + 2) v) := by
    rw [pullCochain_transferHom_capBack]
    funext g
    rw [hw]
    refine congrFun (congrArg DFunLike.coe (congrArg chainEval (funext fun x => ?_))) _
    simp [TrivialCup.mulAt, one, Function.comp_def]
  have h0v : ∀ {m : ℕ} (u : (Fin (m + 2) → G) → k),
      pullCochain (0 : Rep.free k G (Fin m → G) ⟶ Rep.free k G (Fin (m + 2) → G)) u = 0 :=
    fun u => funext fun g => by simp [pullCochain]
  cases n with
  | zero =>
    rw [← map_zero (π (Rep.trivial k G k) 0).hom]
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
    rw [hFw, map_zero, pullCochain_eq_of_homotopy (MonoidHom.id G) hh₀ v]
    exact h0v _
  | succ i =>
    rw [← map_zero (π (Rep.trivial k G k) (i + 1)).hom]
    refine π_eq_of_sub_eq_d (pullCochain (h i) (iCocycles (Rep.trivial k G k) (i + 1 + 2) v)) ?_
    rw [hFw, map_zero]
    refine Eq.trans ?_ (pullCochain_sub_eq_d_of_homotopy (MonoidHom.id G) (hs i) v)
    erw [h0v]

/-- **Pull-backs of classes of the base integrate to zero.** -/
theorem IsTransfer.π_eval_eq_zero_of_map (hT : IsTransfer p T) {n : ℕ}
    (v : groupCohomology (Rep.trivial k G k) (n + 2)) {f : cocycles (Rep.trivial k E k) (n + 2)}
    (hf : π (Rep.trivial k E k) (n + 2) f =
      groupCohomology.map (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _) (n + 2) v)
    {w : cocycles (Rep.trivial k G k) n}
    (hw : ∀ g, iCocycles (Rep.trivial k G k) n w g =
      chainEval (iCocycles (Rep.trivial k E k) (n + 2) f) (T n g)) :
    π (Rep.trivial k G k) n w = 0 := by
  induction v using groupCohomology_induction_on with
  | h z =>
    let f' := cocyclesMap (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _) (n + 2) z
    have hf' : iCocycles (Rep.trivial k E k) (n + 2) f' =
        fun x => iCocycles (Rep.trivial k G k) (n + 2) z (p ∘ x) :=
      iCocycles_cocyclesMap z
    obtain ⟨w', hw'⟩ := exists_cocycle_pullCochain p (hT.transferHom_comm n) f'
    rw [pullCochain_transferHom] at hw'
    rw [hT.π_eq_of_π_eq (hf.trans (π_eq_map_of_iCocycles z hf').symm) hw (congrFun hw')]
    exact hT.π_eval_eq_zero z fun g => by rw [congrFun hw', hf']

/-- **The projection formula on cocycles**: the integral of `p^* v ∪ a` is `v ∪` the integral of
`a`. -/
theorem IsTransfer.π_eval_cocycleMul (hT : IsTransfer p T) {n j N : ℕ} (h : n + j = N)
    (v : cocycles (Rep.trivial k G k) n) (a : cocycles (Rep.trivial k E k) (j + 2))
    {w : cocycles (Rep.trivial k G k) j}
    (hw : ∀ g, iCocycles (Rep.trivial k G k) j w g =
      chainEval (iCocycles (Rep.trivial k E k) (j + 2) a) (T j g))
    {c c' : cocycles (Rep.trivial k G k) N}
    (hc : ∀ g, iCocycles (Rep.trivial k G k) N c g =
      chainEval (TrivialCup.mulAt (show n + (j + 2) = N + 2 by omega)
        (fun x => iCocycles (Rep.trivial k G k) n v (p ∘ x))
        (iCocycles (Rep.trivial k E k) (j + 2) a)) (T N g))
    (hc' : iCocycles (Rep.trivial k G k) N c' =
      TrivialCup.mulAt h (iCocycles (Rep.trivial k G k) n v) (iCocycles (Rep.trivial k G k) j w)) :
    π (Rep.trivial k G k) N c = π (Rep.trivial k G k) N c' := by
  obtain rfl : N = j + n := by omega
  let a' := iCocycles (Rep.trivial k E k) (j + 2) a
  let w' := iCocycles (Rep.trivial k G k) j w
  let F : ∀ m, Rep.free k G (Fin (j + m) → G) ⟶ Rep.free k G (Fin m → G) := fun m =>
    transferHom T (j + m) ≫ capBack p (show m + (j + 2) = j + m + 2 by omega) a'
  let F' : ∀ m, Rep.free k G (Fin (j + m) → G) ⟶ Rep.free k G (Fin m → G) := fun m =>
    capBack (MonoidHom.id G) (show m + j = j + m by omega) w'
  have hF : ∀ m, F (m + 1) ≫ barComplex.d k G m = barComplex.d k G (j + m) ≫ F m := fun m =>
    hT.transferHom_capBack_comm _ _ (TrivialCup.d_iCocycles a)
  have hF' : ∀ m, F' (m + 1) ≫ barComplex.d k G m = barComplex.d k G (j + m) ≫ F' m := fun m =>
    capBack_comm (MonoidHom.id G) _ _ (TrivialCup.d_iCocycles w)
  have hone : ∀ x, pullCochain (F 0) (fun _ => 1) x = pullCochain (F' 0) (fun _ => 1) x :=
      fun x => by
    rw [pullCochain_transferHom_capBack, ← Category.id_comp (F' 0), pullCochain_comp_capBack]
    change _ = evalChain _ (single x (MonoidAlgebra.single 1 1))
    rw [evalChain_single, one_mul]
    refine Eq.trans ?_ (Eq.trans (hw x).symm ?_)
    · refine congrFun (congrArg DFunLike.coe (congrArg chainEval (funext fun y => ?_))) _
      simp [TrivialCup.mulAt, a']
    · simp [TrivialCup.mulAt, w']
  have h0 : ∀ x, ∃ b, (barComplex.d k G 0).hom b = (F 0 - F' 0).hom (gen k x) := fun x => by
    obtain ⟨b, hb⟩ := exists_barD_zero_eq ((F 0 - F' 0).hom (gen k x)) ![]
    refine ⟨b, hb.trans ?_⟩
    rw [show evalChain (fun _ => (1 : k)) ((F 0 - F' 0).hom (gen k x)) =
      pullCochain (F 0) (fun _ => 1) x - pullCochain (F' 0) (fun _ => 1) x from map_sub _ _ _,
      hone, sub_self]
    simp
  choose b hb using h0
  obtain ⟨H, hH₀, hH⟩ := exists_shiftedLift_homotopy (P := fun m => Rep.free k G (Fin (j + m) → G))
    (C := fun m => Rep.free k G (Fin m → G)) (fun m => barComplex.d k G (j + m))
    (fun m => inducedBarD k (MonoidHom.id G) m)
    (fun m => inducedBarD_comp k (MonoidHom.id G) (j + m))
    (fun m => inducedBarD_comp k (MonoidHom.id G) m) exact_barD F F' hF hF'
    ⟨Rep.freeLift k G _ b, free_ext k G _ _ _ fun x => by
      refine (congrArg (barComplex.d k G 0).hom (freeLift_hom_single b x 1 1)).trans ?_
      rw [map_one, one_smul]
      exact hb x⟩
  have hcF : iCocycles (Rep.trivial k G k) (j + n) c =
      pullCochain (F n) (iCocycles (Rep.trivial k G k) n v) := by
    rw [pullCochain_transferHom_capBack]; exact funext hc
  have hcF' : iCocycles (Rep.trivial k G k) (j + n) c' =
      pullCochain (F' n) (iCocycles (Rep.trivial k G k) n v) := by
    rw [hc', ← Category.id_comp (F' n), pullCochain_comp_capBack]
    funext g
    change _ = evalChain _ (single g (MonoidAlgebra.single 1 1))
    rw [evalChain_single, one_mul]
    rfl
  cases n with
  | zero =>
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles _ (j + 0))).1 inferInstance
    rw [hcF, hcF']
    exact pullCochain_eq_of_homotopy (MonoidHom.id G) hH₀ v
  | succ i =>
    refine π_eq_of_sub_eq_d (n := j + i)
      (pullCochain (H i) (iCocycles (Rep.trivial k G k) (i + 1) v)) ?_
    erw [hcF, hcF']
    exact pullCochain_sub_eq_d_of_homotopy (MonoidHom.id G) (hH i) v

/-- **The projection formula**: the integral of `p^* b ∪ a` is `b ∪` the integral of `a`. -/
theorem IsTransfer.π_eval_trivialCup (hT : IsTransfer p T) {n j : ℕ}
    (b : groupCohomology (Rep.trivial k G k) n) {a : cocycles (Rep.trivial k E k) (j + 2)}
    {w : cocycles (Rep.trivial k G k) j}
    (hw : ∀ g, iCocycles (Rep.trivial k G k) j w g =
      chainEval (iCocycles (Rep.trivial k E k) (j + 2) a) (T j g))
    {f : cocycles (Rep.trivial k E k) (n + j + 2)} {c : cocycles (Rep.trivial k G k) (n + j)}
    (hf : π (Rep.trivial k E k) (n + j + 2) f = trivialCup n (j + 2)
      (groupCohomology.map (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _) n b)
      (π (Rep.trivial k E k) (j + 2) a))
    (hc : ∀ g, iCocycles (Rep.trivial k G k) (n + j) c g =
      chainEval (iCocycles (Rep.trivial k E k) (n + j + 2) f) (T (n + j) g)) :
    π (Rep.trivial k G k) (n + j) c = trivialCup n j b (π (Rep.trivial k G k) j w) := by
  induction b using groupCohomology_induction_on with
  | h v =>
    let v' := cocyclesMap (A := Rep.trivial k G k) (B := Rep.trivial k E k) p (𝟙 _) n v
    have hv : π (Rep.trivial k E k) n v' = groupCohomology.map (A := Rep.trivial k G k)
        (B := Rep.trivial k E k) p (𝟙 _) n (π (Rep.trivial k G k) n v) :=
      π_eq_map_of_iCocycles v (iCocycles_cocyclesMap v)
    rw [← hv, EilenbergMacLane.trivialCup_π_cocycles] at hf
    rw [EilenbergMacLane.trivialCup_π_cocycles]
    obtain ⟨c₁, hc₁⟩ := exists_cocycle_pullCochain p (hT.transferHom_comm (n + j))
      (cocycleMul (p := n) (q := j + 2) v' a : cocycles (Rep.trivial k E k) (n + j + 2))
    rw [pullCochain_transferHom] at hc₁
    refine (hT.π_eq_of_π_eq (n := n + j) (f' := cocycleMul (p := n) (q := j + 2) v' a) hf hc
      (congrFun hc₁)).trans ?_
    refine hT.π_eval_cocycleMul rfl v a hw (fun g => ?_) (iCocycles_cocycleMul v w)
    rw [congrFun hc₁ g]
    refine congrFun (congrArg DFunLike.coe (congrArg chainEval
      ((iCocycles_cocycleMul (p := n) (q := j + 2) v' a).trans ?_))) _
    rw [iCocycles_cocyclesMap]

end StableMappingClass
