/-
Capping transfers with a two-cocycle: the projection formula.
-/
import Canon.Lemmas.StableMappingClass.GroupHomology.ShiftedLift
import Canon.Lemmas.StableMappingClass.GroupHomology.TransferCohomology

/-!
# The projection formula

For a two-cocycle `u` of `E` the cap `[x₁|…|xₙ₊₂] ↦ u(x₁,x₂) p(x₁x₂)[p x₃|…|p xₙ₊₂]` is a map of
complexes from the induced bar complex to the bar complex of `G`, two degrees down.  After a
transfer it is a map of the bar complex to itself, so homotopic to a multiple of the identity,
the factor being the value of `u` on the cycle in degree zero.  Hence integration along the fibre
of `u ∪ p*v` is that value times `v`.
-/

universe u

open CategoryTheory Finsupp Rep groupCohomology

noncomputable section

namespace StableMappingClass

variable {k : Type u} [CommRing k] {E G : Type u} [Group E] [Group G] (p : E →* G)

/-- The value of the map out of a free representation with given values on the generators. -/
theorem freeLift_hom_single {α β : Type u} (f : α → (β →₀ MonoidAlgebra k G)) (x : α) (γ : G)
    (r : k) : (Rep.freeLift k G (Rep.free k G β) f).hom (single x (.single γ r)) =
      r • (Representation.free k G β) γ (f x) :=
  Representation.freeLift_single_single (Representation.free k G β) x γ r f

/-- The cap with a two-cochain, in each degree. -/
def capTwo (u : (Fin 2 → E) → k) (n : ℕ) :
    Rep.free k G (Fin (n + 2) → E) ⟶ Rep.free k G (Fin n → G) :=
  Rep.freeLift k G _ fun x =>
    single (fun i : Fin n => p (x i.succ.succ)) (.single (p (x 0 * x 1)) (u ![x 0, x 1]))

/-- The cap on a generator times a group element. -/
theorem capTwo_single (u : (Fin 2 → E) → k) (n : ℕ) (x : Fin (n + 2) → E) (γ : G) (r : k) :
    (capTwo p u n).hom (single x (.single γ r)) =
      single (fun i : Fin n => p (x i.succ.succ))
        (.single (γ * p (x 0 * x 1)) (r * u ![x 0, x 1])) := by
  rw [capTwo, freeLift_hom_single]
  simp

/-- The cocycle identity of a two-cochain with zero coboundary. -/
theorem cocycleTwo_eq {u : (Fin 2 → E) → k}
    (hu : inhomogeneousCochains.d (Rep.trivial k E k) 2 u = 0) (a b c : E) :
    u ![a, b] = u ![b, c] - u ![a * b, c] + u ![a, b * c] := by
  have h := congrFun hu ![a, b, c]
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three] at h
  have h0 : (0 : Fin 3).contractNth (· * ·) ![a, b, c] = ![a * b, c] := by
    funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).contractNth (· * ·) ![a, b, c] = ![a, b * c] := by
    funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).contractNth (· * ·) ![a, b, c] = ![a, b] := by
    funext i; fin_cases i <;> rfl
  have ht : (fun i : Fin 2 => ![a, b, c] i.succ) = ![b, c] := by funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, ht] at h
  change u ![b, c] + ((-1 : k) ^ 1 • u ![a * b, c] + (-1 : k) ^ 2 • u ![a, b * c] +
    (-1 : k) ^ 3 • u ![a, b]) = 0 at h
  simp only [smul_eq_mul] at h
  linear_combination -h

/-- A later face keeps the first two entries and is a face of the other entries. -/
theorem contractNth_succ_succ {n : ℕ} (j : Fin (n + 1)) (x : Fin (n + 3) → E) :
    (fun i : Fin n => j.succ.succ.contractNth (· * ·) x i.succ.succ) =
        j.contractNth (· * ·) (fun i : Fin (n + 1) => x i.succ.succ) ∧
      j.succ.succ.contractNth (· * ·) x 0 = x 0 ∧ j.succ.succ.contractNth (· * ·) x 1 = x 1 := by
  refine ⟨?_, by simp [Fin.contractNth], by simp [Fin.contractNth]⟩
  funext i
  simp only [Fin.contractNth, Fin.val_succ, add_lt_add_iff_right, add_left_inj]
  split_ifs <;> rfl

/-- The cap of the boundary of a generator: the first three faces and the later ones. -/
theorem capTwo_boundary (u : (Fin 2 → E) → k) (n : ℕ) (x : Fin (n + 2 + 1) → E) :
    (capTwo p u n).hom ((inducedBarD k p (n + 2)).hom (single x (.single 1 1))) =
      single (fun i : Fin n => p (x i.succ.succ.succ))
          (.single (p (x 0) * (p (x 1) * p (x 2)))
            (u ![x 1, x 2] - u ![x 0 * x 1, x 2] + u ![x 0, x 1 * x 2])) +
        ∑ j : Fin (n + 1), single (fun i : Fin n => p (j.contractNth (α := E) (· * ·)
            (fun i => x i.succ.succ) i))
          (.single (p (x 0) * p (x 1)) (u ![x 0, x 1] * (-1) ^ ((j : ℕ) + 1))) := by
  rw [inducedBarD_single, map_add, map_sum, capTwo_single]
  refine (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ =>
    capTwo_single p u n (j.contractNth (· * ·) x) 1 _)).trans ?_
  rw [Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 1)]
  simp only [one_mul]
  have h0 : (fun i : Fin n => p ((0 : Fin (n + 3)).contractNth (· * ·) x i.succ.succ)) =
      fun i => p (x i.succ.succ.succ) := by
    funext i; simp [Fin.contractNth]
  have h1 : (fun i : Fin n => p ((Fin.succ 0 : Fin (n + 3)).contractNth (· * ·) x i.succ.succ)) =
      fun i => p (x i.succ.succ.succ) := by
    funext i; simp [Fin.contractNth]
  have h00 : (0 : Fin (n + 3)).contractNth (· * ·) x 0 = x 0 * x 1 := by
    simp [Fin.contractNth]
  have h01 : (0 : Fin (n + 3)).contractNth (· * ·) x 1 = x 2 := by
    simp [Fin.contractNth]
  have h10 : (Fin.succ 0 : Fin (n + 3)).contractNth (· * ·) x 0 = x 0 := by
    simp [Fin.contractNth]
  have h11 : (Fin.succ 0 : Fin (n + 3)).contractNth (· * ·) x 1 = x 1 * x 2 := by
    simp [Fin.contractNth]
  rw [h0, h1, h00, h01, h10, h11, ← add_assoc, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [← single_add, ← single_add, map_mul, map_mul, map_mul]
    simp [MonoidAlgebra.single_add, mul_assoc, pow_succ, sub_eq_add_neg]
  · obtain ⟨e0, e1, e2⟩ := contractNth_succ_succ j x
    rw [e1, e2, map_mul, ← e0]
    simp [pow_succ, mul_comm]

/-- **The cap with a cocycle is a map of complexes.** -/
theorem capTwo_comm {u : (Fin 2 → E) → k}
    (hu : inhomogeneousCochains.d (Rep.trivial k E k) 2 u = 0) (n : ℕ) :
    capTwo p u (n + 1) ≫ barComplex.d k G n = inducedBarD k p (n + 2) ≫ capTwo p u n := by
  refine free_ext k G _ _ _ fun x => ?_
  refine Eq.trans ?_ (capTwo_boundary p u n x).symm
  refine (congrArg (barComplex.d k G n).hom (capTwo_single p u (n + 1) x 1 1)).trans ?_
  rw [← inducedBarD_id, inducedBarD_single, one_mul, one_mul, MonoidHom.id_apply, map_mul,
    mul_assoc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [← cocycleTwo_eq hu]
    rfl
  · rw [← Function.comp_def (f := p) (g := fun i : Fin (n + 1) => x i.succ.succ),
      ← Fin.comp_contractNth _ _ (map_mul p)]
    rfl

/-- A zero chain of the bar complex differs from its total coefficient by a boundary. -/
theorem exists_barD_zero_eq (v : (Fin 0 → G) →₀ MonoidAlgebra k G) (x₀ : Fin 0 → G) :
    ∃ b, (barComplex.d k G 0).hom b =
      v - single x₀ (.single 1 (evalChain (fun _ => (1 : k)) v)) := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', by rw [map_add, ha', hb', map_add, MonoidAlgebra.single_add, single_add]; abel⟩
  | single x a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' + b', by
        rw [map_add, ha', hb', single_add, map_add, MonoidAlgebra.single_add, single_add]; abel⟩
    | single γ r =>
      refine ⟨single ![γ] (.single 1 r), ?_⟩
      rw [← inducedBarD_id, inducedBarD_single, Fin.sum_univ_one, evalChain_single]
      rw [Subsingleton.elim (fun i : Fin 0 => (![γ] : Fin 1 → G) i.succ) x,
        Subsingleton.elim ((0 : Fin 1).contractNth (· * ·) ![γ]) x, Subsingleton.elim x₀ x]
      simp [sub_eq_add_neg]

/-- The bar complex is exact in positive degrees. -/
theorem exact_barD (n : ℕ) :
    (ShortComplex.mk _ _ (inducedBarD_comp k (MonoidHom.id G) n)).Exact := by
  have h1 : (barComplex k G).ExactAt (n + 1) := by
    exact (barResolution k G).complex_exactAt_succ n
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)] at h1
  refine (ShortComplex.exact_iff_of_iso (S₁ := (barComplex k G).sc' (n + 1 + 1) (n + 1) n)
    (S₂ := ShortComplex.mk _ _ (inducedBarD_comp k (MonoidHom.id G) n))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_)).1 h1
  · exact (Category.id_comp _).trans ((barComplex.d_def k (G := G) (n := n + 1)).symm.trans
      (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans ((barComplex.d_def k (G := G) (n := n)).symm.trans
      (Category.comp_id _).symm)

/-- The multiple of the identity of the bar complex in each degree. -/
def scalarMap (c : k) (n : ℕ) : Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin n → G) :=
  c • 𝟙 _

/-- The value of the multiple of the identity. -/
theorem scalarMap_apply (c : k) (n : ℕ) (v : (Fin n → G) →₀ MonoidAlgebra k G) :
    (scalarMap c n).hom v = c • v := by
  rw [scalarMap, Rep.smul_hom]
  rfl

/-- The values of a pull-back along the cap. -/
theorem pullCochain_comp_capTwo {n : ℕ}
    (φ : Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → E))
    (u : (Fin 2 → E) → k) (v : (Fin n → G) → k) :
    pullCochain (φ ≫ capTwo p u n) v =
      pullCochain φ fun x => u ![x 0, x 1] * v fun i => p (x i.succ.succ) := by
  funext g
  change evalChain v ((capTwo p u n).hom (φ.hom (single g (.single 1 1)))) = _
  rw [evalChain_hom]
  refine congrFun (congrArg DFunLike.coe (congrArg evalChain (funext fun x => ?_))) _
  rw [capTwo_single, evalChain_single, one_mul]

/-- **The projection formula.**  For a map of complexes `f` from the bar complex of `G` into the
induced bar complex two degrees up, the pull-back of `u ∪ p*v` has the class `c • v`, where `c` is
the value of `u` on `f` in degree zero. -/
theorem π_pullCochain_cap {f : ∀ i, Rep.free k G (Fin i → G) ⟶ Rep.free k G (Fin (i + 2) → E)}
    (hf : ∀ i, f (i + 1) ≫ inducedBarD k p (i + 2) = barComplex.d k G i ≫ f i)
    (u : cocycles (Rep.trivial k E k) 2) (c : k)
    (hc : ∀ x, pullCochain (f 0) (iCocycles (Rep.trivial k E k) 2 u) x = c)
    {n : ℕ} (v : cocycles (Rep.trivial k G k) n) (w : cocycles (Rep.trivial k G k) n)
    (hw : iCocycles (Rep.trivial k G k) n w = pullCochain (f n) fun x : Fin (n + 2) → E =>
      iCocycles (Rep.trivial k E k) 2 u ![x 0, x 1] *
        iCocycles (Rep.trivial k G k) n v fun i => p (x i.succ.succ)) :
    π (Rep.trivial k G k) n w = c • π (Rep.trivial k G k) n v := by
  set U : (Fin 2 → E) → k := iCocycles (Rep.trivial k E k) 2 u with hU
  let F : ∀ i, Rep.free k G (Fin i → G) ⟶ Rep.free k G (Fin i → G) :=
    fun i => f i ≫ capTwo p U i
  have hF : ∀ i, F (i + 1) ≫ inducedBarD k (MonoidHom.id G) i = barComplex.d k G i ≫ F i :=
    fun i => by
      change (f (i + 1) ≫ capTwo p U (i + 1)) ≫ barComplex.d k G i = _
      exact (Category.assoc _ _ _).trans ((congrArg (f (i + 1) ≫ ·)
        (capTwo_comm p (TrivialCup.d_iCocycles u) i)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ capTwo p U i) (hf i)).trans (Category.assoc _ _ _))))
  have hI : ∀ i, scalarMap c (i + 1) ≫ inducedBarD k (MonoidHom.id G) i =
      barComplex.d k G i ≫ scalarMap (k := k) (G := G) c i :=
    fun i => by simp [scalarMap, inducedBarD_id]
  have h0 : ∀ x : Fin 0 → G, ∃ b, (barComplex.d k G 0).hom b =
      (F 0).hom (single x (.single 1 1)) - (scalarMap c 0).hom (single x (.single 1 1)) := by
    intro x
    obtain ⟨b, hb⟩ := exists_barD_zero_eq ((F 0).hom (single x (.single 1 1))) x
    refine ⟨b, hb.trans ?_⟩
    rw [scalarMap_apply]
    have hval : evalChain (fun _ => (1 : k)) ((F 0).hom (single x (.single 1 1))) = c := by
      refine (congrFun (pullCochain_comp_capTwo p (f 0) U fun _ => 1) x).trans ?_
      refine Eq.trans ?_ (hc x)
      congr 1
      funext y
      rw [mul_one]
      congr 1
      funext i; fin_cases i <;> rfl
    rw [hval]
    simp
  choose b hb using h0
  obtain ⟨h, h₀, hs⟩ := exists_shiftedLift_homotopy (P := fun i => Rep.free k G (Fin i → G))
    (C := fun i => Rep.free k G (Fin i → G)) (fun i => barComplex.d k G i)
    (fun i => inducedBarD k (MonoidHom.id G) i) (fun i => inducedBarD_comp k (MonoidHom.id G) i)
    (fun i => inducedBarD_comp k (MonoidHom.id G) i) exact_barD F (scalarMap c) hF hI
    ⟨Rep.freeLift k G _ b, free_ext k G _ _ _ fun x => by
      refine (congrArg (barComplex.d k G 0).hom (Representation.freeLift_single_single
        (Representation.free k G (Fin 1 → G)) x 1 1 b)).trans ?_
      rw [map_one, one_smul]
      exact (hb x).trans rfl⟩
  have hsmul : pullCochain (scalarMap c n) (iCocycles (Rep.trivial k G k) n v) =
      iCocycles (Rep.trivial k G k) n (c • v) := by
    funext g
    rw [map_smul]
    change evalChain _ ((scalarMap c n).hom _) = c • _
    rw [scalarMap_apply, map_smul, evalChain_single, one_mul]
  have hw' : iCocycles (Rep.trivial k G k) n w =
      pullCochain (F n) (iCocycles (Rep.trivial k G k) n v) :=
    hw.trans (pullCochain_comp_capTwo p (f n) U _).symm
  rw [← map_smul]
  cases n with
  | zero =>
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
    rw [hw', ← hsmul]
    exact pullCochain_eq_of_homotopy (MonoidHom.id G) h₀ v
  | succ i =>
    refine π_eq_of_sub_eq_d (pullCochain (h i) (iCocycles (Rep.trivial k G k) (i + 1) v)) ?_
    rw [hw', ← hsmul]
    exact pullCochain_sub_eq_d_of_homotopy (MonoidHom.id G) (hs i) v

end StableMappingClass
