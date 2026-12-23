/-
Existence of a module category over the Verlinde category of quantum sl₂ with a given fusion graph.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualPower
import Canon.Lemmas.KazhdanWenzl.TLEndHom
import Canon.Lemmas.Ostrik.Existence.GraphSchur
import Canon.Lemmas.Ostrik.LevelGraph
import Canon.Lemmas.QuantumSl2.VerlindePower
import Canon.Lemmas.TensorCat.UnitaryRestrict
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# A module category with a given graph

Let `K ≥ 1`, `s ^ 2 = exp (π i / (K + 2))` and let `Gr` be a finite graph with a positive
eigenvector of eigenvalue `2 cos (π / (K + 2))`. The endofunctor of the graph on the families of
vector spaces on its vertices then satisfies every relation of the fundamental object of the
Verlinde category `QuantumSl2.VerlindeCat s`, so it extends to an action of this category.

* `TensorCat.Ostrik.GraphModule.exists_monoidal_functor`: the monoidal functor to endofunctors.
* `TensorCat.Ostrik.exists_moduleCategory_of_eigenvector`: the module category, with its Schur
  family and its table.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple MonoidalCategory
  MonoidalOpposite QuantumSl2 KazhdanWenzl

namespace TensorCat.Ostrik

attribute [local instance] endofunctorMonoidalCategory Preadditive.monoidalOpposite
  Linear.monoidalOpposite

namespace GraphModule

variable {I : Type} [Fintype I] [DecidableEq I] (Gr : SimpleGraph I) [DecidableRel Gr.Adj]

omit [Fintype I] [DecidableEq I] [DecidableRel Gr.Adj] in
/-- Square roots of the ratios of a positive function, with signs by an order of the vertices,
multiply to `-1` with their opposites and have the ratios as squares. -/
theorem exists_edge_weights [Finite I] (μ : I → ℝ) (hμ : ∀ i, 0 < μ i) :
    ∃ c : I → I → ℝ, (∀ w v, Gr.Adj v w → c w v * c v w = -1) ∧
      ∀ w v, μ w * c w v ^ 2 = μ v := by
  have := Fintype.ofFinite I
  let e := Fintype.equivFin I
  refine ⟨fun w v => (if e w < e v then 1 else -1) * Real.sqrt (μ v / μ w), fun w v h => ?_,
    fun w v => ?_⟩
  · have hne : e w ≠ e v := fun he => h.ne (e.injective he).symm
    have hsq : Real.sqrt (μ v / μ w) * Real.sqrt (μ w / μ v) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg (hμ v).le (hμ w).le),
        div_mul_div_cancel₀ (hμ w).ne', div_self (hμ v).ne', Real.sqrt_one]
    rcases lt_or_gt_of_ne hne with h' | h'
    · simp only [if_pos h', if_neg (not_lt.2 h'.le)]
      linear_combination -hsq
    · simp only [if_neg (not_lt.2 h'.le), if_pos h']
      linear_combination -hsq
  · have h : ((if e w < e v then 1 else -1 : ℝ)) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [mul_pow, h, one_mul, Real.sq_sqrt (div_nonneg (hμ v).le (hμ w).le),
      mul_div_cancel₀ _ (hμ w).ne']

/-- **The fundamental object acts by the endofunctor of the graph.** -/
theorem exists_monoidal_functor {K : ℕ} (hK : 1 ≤ K) (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2))) [Nonempty I]
    (μ : I → ℝ) (hpos : ∀ i, 0 < μ i)
    (hev : ∀ u, ∑ w : {w // Gr.Adj w u}, μ w.1 = 2 * Real.cos (Real.pi / (K + 2)) * μ u) :
    ∃ (F : (VerlindeCat s)ᴹᵒᵖ ⥤ LinearEndofunctor ℂ (Fam I)) (_ : F.Monoidal) (_ : F.Additive),
      F.Linear ℂ ∧ Nonempty (F.obj (mop (VerlindeCat.fundamental s)) ≅ graphEndo Gr) := by
  have : MonoidalPreadditive (VerlindeCat s)ᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
  have : MonoidalLinear ℂ (VerlindeCat s)ᴹᵒᵖ := MonoidalLinear.monoidalOpposite ℂ
  have hp := TemperleyLiebB.isPrimitiveRoot_pow_four_of_sq_eq K s hs
  have hℓ : 2 ≤ K + 2 := by omega
  let d : ℝ := 2 * Real.cos (Real.pi / (K + 2))
  have hd : 0 < d := by
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    refine mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · exact lt_trans (neg_lt_zero.2 (by positivity)) (by positivity)
    · rw [div_lt_div_iff₀ (by linarith) two_pos]
      nlinarith [Real.pi_pos]
  obtain ⟨c, hc, hc2⟩ := exists_edge_weights Gr μ hpos
  have hδ : ∀ w, -∑ v : {v // Gr.Adj v w}, c w v ^ 2 = -d := fun w => by
    rw [neg_inj]
    refine mul_left_cancel₀ (hpos w).ne' ?_
    rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ => hc2 w v.1, hev w]
    ring
  let _ := exactPairing Gr hc
  let _ := VerlindeCat.exactPairing s
  let δ : ℂ := ((-d : ℝ) : ℂ)
  have hδ0 : δ ≠ 0 := Complex.ofReal_ne_zero.2 (neg_ne_zero.2 hd.ne')
  have hloopV : η_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s) ≫
      ε_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s) = δ • 𝟙 (𝟙_ (VerlindeCat s)) :=
    (VerlindeCat.cup_comp_cap s).trans (by rw [loopValue_eq K s hs])
  have h4 : (s : ℂ) ^ 4 ≠ -1 := fun h => by
    have h2 := hp.pow_ne_one_of_pos_of_lt (l := 2) two_ne_zero (by omega)
    rw [h] at h2
    exact h2 (by norm_num)
  obtain ⟨e0⟩ := VerlindeCat.nonempty_weylSeq_zero_iso hℓ hp
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ (VerlindeCat s)))) := by
    refine bijective_algebraMap_end_of_scalar (fun h => ?_) fun f => ?_
    · refine VerlindeCat.id_weylSeq_ne_zero hℓ hp K rfl ⟨0, by omega⟩ ?_
      exact e0.hom_inv_id.symm.trans (by rw [← Category.id_comp e0.inv, h, zero_comp, comp_zero])
    · obtain ⟨r, hr⟩ := VerlindeCat.end_weylSeq hℓ hp 0 (e0.hom ≫ f ≫ e0.inv)
      refine ⟨r, ?_⟩
      have := congrArg (fun g => e0.inv ≫ g ≫ e0.hom) hr
      simpa using this
  have hS : (∑ v, (μ v : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
    exact (Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty).ne'
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hone : ∀ m, weightTrace Gr μ m 1 = (d : ℂ) ^ m * ∑ v, (μ v : ℂ) := fun m => by
    induction m with
    | zero => rw [weightTrace_zero_one, pow_zero, one_mul]
    | succ m ih =>
      have h := weightTrace_whiskerRight Gr μ hev (1 : End (lpow (graphEndo Gr) m))
      rw [End.one_def, id_whiskerRight, ← End.one_def] at h
      change weightTrace Gr μ (m + 1) 1 = (d : ℂ) * weightTrace Gr μ m 1 at h
      rw [h, ih, pow_succ]
      ring
  let τ : ∀ m, End (lpow (graphEndo Gr) m) →ₗ[ℂ] ℂ := fun m =>
    ((d : ℂ) ^ m * ∑ v, (μ v : ℂ))⁻¹ • weightTrace Gr μ m
  have hτ : ∀ m x, τ m x = ((d : ℂ) ^ m * ∑ v, (μ v : ℂ))⁻¹ * weightTrace Gr μ m x :=
    fun m x => rfl
  obtain ⟨Ψ⟩ := exists_endHom_of_markov (k := ℂ) (VerlindeCat.fundamental s) hloopV hunit
    (VerlindeCat.adjoin_range_tlEnd_eq_top hℓ hp)
    (fun n => by
      obtain ⟨τ', h1, h2, h3⟩ := VerlindeCat.exists_markov_trace hℓ hp h4 n
      refine ⟨τ', h1, h2, fun j x hx => ?_⟩
      rw [show δ = -((s : ℂ) ^ 2) - (s : ℂ)⁻¹ ^ 2 from (loopValue_eq K s hs).symm]
      exact h3 j x hx)
    (X' := graphEndo Gr) (δ := δ) (cup_comp_cap Gr hδ) τ
    (fun m => by
      rw [hτ, hone, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hd') hS)])
    (fun m x y => by rw [hτ, hτ, weightTrace_mul_comm])
    (fun m y => by
      rw [hτ, hτ, pow_succ]
      erw [weightTrace_whiskerRight Gr μ hev y]
      field_simp
      rfl)
    (fun m y => by
      rw [hτ, hτ]
      erw [weightTrace_lastTwo_mul_whiskerRight Gr (fun w u _ => hc2 w u) y]
      simp only [δ, Complex.ofReal_neg, pow_succ]
      field_simp)
    (fun n x hx h => by
      rw [range_revPlace] at hx
      refine eq_zero_of_weightTrace_mul_eq_zero Gr hpos hx fun y hy => ?_
      have h' := h y (by rw [range_revPlace]; exact hy)
      rw [hτ] at h'
      exact (mul_eq_zero.1 h').resolve_left
        (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hd') hS)))
  let p : ExactPairing (mop (VerlindeCat.fundamental s)) (mop (VerlindeCat.fundamental s)) :=
    TensorCat.exactPairingMop _ _
  have hzero : ∀ m m', ¬ m ≡ m' [MOD 2] →
      ∀ f : lpow (mop (VerlindeCat.fundamental s)) m ⟶ lpow (mop (VerlindeCat.fundamental s)) m',
        f = 0 := fun m m' h f => by
    refine Quiver.Hom.unmop_inj ?_
    have := VerlindeCat.hom_tensorPow_eq_zero hℓ hp K rfl h
      ((mopPowIso _ m).hom ≫ f.unmop ≫ (mopPowIso _ m').inv)
    rw [← cancel_mono (mopPowIso _ m').inv, ← cancel_epi (mopPowIso _ m).hom, this]
    simp [unmop_zero]
  obtain ⟨Φ, -, -⟩ := Ψ.exists_powerHom_of_pairing p (exactPairing Gr hc) hδ0
    (Quiver.Hom.unmop_inj hloopV) (cup_comp_cap Gr hδ) hzero fun m => by
      have h := Ψ.hom_ePlace (m + 2) m le_rfl
      rwa [ePlace_last, ePlace_last] at h
  have hgen : RetractPres.Generates (lpow (mop (VerlindeCat.fundamental s))) := fun Y => by
    obtain ⟨D⟩ := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp K rfl (unmop Y)
    have hR := fun j => VerlindeCat.nonempty_retract_weylSeq_tensorPow hℓ hp K rfl
      (D.idx j : ℕ) (by omega)
    refine ⟨D.n, fun j => (D.idx j : ℕ), ⟨⟨fun j => Quiver.Hom.mop
      (D.π j ≫ (hR j).some.i ≫ (mopPowIso _ _).hom), fun j => Quiver.Hom.mop
      ((mopPowIso _ _).inv ≫ (hR j).some.r ≫ D.ι j), Quiver.Hom.unmop_inj ?_⟩⟩⟩
    rw [unmop_sum]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans D.total
    change (D.π j ≫ (hR j).some.i ≫ (mopPowIso _ _).hom) ≫
      (mopPowIso _ _).inv ≫ (hR j).some.r ≫ D.ι j = D.π j ≫ D.ι j
    simp [(hR j).some.retract_assoc]
  have := fgModuleCat_hasFiniteBiproducts ℂ
  have := discrete_functor_hasFiniteBiproducts I (FGModuleCat.{0} ℂ)
  exact Φ.exists_monoidal_functor hgen

end GraphModule

open GraphModule MonoidalLeftAction

/-- **A module category with a given graph.** Let `K ≥ 1`, `s ^ 2 = exp (π i / (K + 2))`, and
`G` a symmetric loopless table with entries at most `1` on a finite non-empty set, with a positive
vector of eigenvalue `2 cos (π / (K + 2))`. There is a finite semisimple module category over
`VerlindeCat s` with a Schur family on which the fundamental object has the table `G`. -/
theorem exists_moduleCategory_of_eigenvector {K : ℕ} (hK : 1 ≤ K) (s : ℂˣ)
    (hs : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2)))
    (I : Type) [Fintype I] [Nonempty I] (G : I → I → ℕ) (hsymm : ∀ i j, G i j = G j i)
    (hloop : ∀ i, G i i = 0) (h1 : ∀ i j, G i j ≤ 1) (v : I → ℝ) (hpos : ∀ i, 0 < v i)
    (hev : ∀ i, ∑ j, (G i j : ℝ) * v j = 2 * Real.cos (Real.pi / (K + 2)) * v i) :
    ∃ (M : Type 1) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalLeftAction (VerlindeCat s) M),
      IsModuleCategory ℂ (VerlindeCat s) M ∧ IsFiniteAbelian ℂ M ∧ IsSemisimple M ∧
      ∃ L : I → M, HomOrthogonal L ∧ (∀ i (f : L i ⟶ L i), ∃ r : ℂ, f = r • 𝟙 (L i)) ∧
        (∀ i, 𝟙 (L i) ≠ 0) ∧ (∀ Z : M, Nonempty (Decomposition L Z)) ∧
        ∀ i j, Module.finrank ℂ (VerlindeCat.fundamental s ⊙ₗ L i ⟶ L j) = G i j := by
  classical
  let Gr : SimpleGraph I :=
    { Adj := fun a b => G a b = 1
      symm := ⟨fun a b h => (hsymm b a).trans h⟩
      loopless := ⟨fun a h => by rw [hloop] at h; exact zero_ne_one h⟩ }
  have hG : ∀ i j, G i j = if Gr.Adj i j then 1 else 0 := fun i j => by
    change G i j = if G i j = 1 then 1 else 0
    have := h1 i j
    split_ifs with h <;> omega
  have hev' : ∀ u, ∑ w : {w // Gr.Adj w u}, v w.1 = 2 * Real.cos (Real.pi / (K + 2)) * v u :=
    fun u => by
      rw [← hev u, ← Finset.sum_subtype (Finset.univ.filter fun w => Gr.Adj w u) (fun w => by simp)
        v, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hsymm u w]
      change (if G w u = 1 then v w else 0) = _
      rcases (show G w u = 0 ∨ G w u = 1 by have := h1 w u; omega) with h | h <;> simp [h]
  obtain ⟨F, hF, hadd, hlin, ⟨e⟩⟩ := GraphModule.exists_monoidal_functor Gr hK s hs v hpos hev'
  let F' : (VerlindeCat s)ᴹᵒᵖ ⥤ Fam I ⥤ Fam I := F ⋙ (linearEndofunctor ℂ (Fam I)).ι
  let _ : MonoidalRightAction (VerlindeCat s)ᴹᵒᵖ (Fam I) :=
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor F'
  let act : MonoidalLeftAction (VerlindeCat s) (Fam I) :=
    leftActionOfMonoidalOppositeRightAction (VerlindeCat s) (Fam I)
  have hL : @ActionLinear ℂ _ (VerlindeCat s) _ _ _ _ (Fam I) _ _ _ act :=
    { add_actionHomLeft := fun f g m =>
        congrArg (fun t => t.hom.app m) (F.map_add (f := f.mop) (g := g.mop))
      actionHomRight_add := fun c {m m'} f g => (F.obj (mop c)).obj.map_add
      smul_actionHomLeft := fun r {c c'} f m =>
        congrArg (fun t => t.hom.app m) (F.map_smul r f.mop)
      actionHomRight_smul := fun r c {m m'} f => (F.obj (mop c)).obj.map_smul r f }
  have hfin : IsFiniteAbelian ℂ (Fam I) := isFiniteAbelian_fam
  have hfus : IsFusion ℂ (VerlindeCat s) :=
    VerlindeCat.isFusion (by omega) (TemperleyLiebB.isPrimitiveRoot_pow_four_of_sq_eq K s hs)
  refine ⟨Fam I, inferInstance, inferInstance, inferInstance, act,
    isModuleCategory_of_isSemisimple ℂ (VerlindeCat s) (Fam I), hfin, isSemisimple_fam,
    vertexObj, homOrthogonal_vertexObj, exists_smul_id_vertexObj, id_vertexObj_ne_zero,
    nonempty_decomposition_vertexObj, fun i j => ?_⟩
  let e' : VerlindeCat.fundamental s ⊙ₗ vertexObj i ≅ (graphFunctor Gr).obj (vertexObj i) :=
    ((linearEndofunctor ℂ (Fam I)).ι.mapIso e).app (vertexObj i)
  rw [(Linear.homCongr ℂ e' (Iso.refl (vertexObj j))).finrank_eq,
    finrank_graphFunctor_vertexObj]
  exact (hG i j).symm

end TensorCat.Ostrik
