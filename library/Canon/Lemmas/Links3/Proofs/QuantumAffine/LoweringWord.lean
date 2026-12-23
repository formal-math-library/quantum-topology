/-
The lowering words modulo their radical are the irreducible highest weight module.
-/
import Canon.Lemmas.Links3.QuantumAffine.HighestWeight
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple
import Canon.Published3.QuantumAffine.HighestWeightModule

/-!
# The module of lowering words

The module of words in the lowering generators, divided by its radical, is the irreducible highest
weight module of the quantum affine algebra; the highest weight consists of the numbers by which the
elements `φ^±` act on the empty word.

## Main results

* `Published3.Links.LoweringWord.exists_equiv`: the isomorphism, for the whole algebra and for the
  lowering generators.
* `Published3.Links.LoweringWord.mem_radical_iff`: a combination of words is in the radical exactly
  when it acts on the highest weight vector of the universal module with a value in the largest
  proper submodule.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.LoweringWord

namespace Published3.Links.LoweringWord

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- A highest weight vector is the image of the class of `1` in the universal highest weight module,
and then the largest proper submodule of this module does not contain this class. -/
theorem exists_verma_hom [Fintype I] {Φ : ℤˣ → I → ℤ → ℂ} (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumGroup.QuantumAffine C q) W] [IsScalarTower ℂ (QuantumGroup.QuantumAffine C q) W]
    {v : W} (hv : IsHighestLWeightVectorOf C q W Φ v) :
    (∃ F : QuantumAffine.VermaModule C q Φ →ₗ[QuantumGroup.QuantumAffine C q] W,
      F ((QuantumAffine.vermaIdeal C q Φ).mkQ 1) = v) ∧
      (QuantumAffine.vermaIdeal C q Φ).mkQ 1 ∉ QuantumAffine.radical C q Φ := by
  set J := QuantumAffine.vermaIdeal C q Φ with hJ
  have hinv : cHalf C q (-1) • v = v := by
    have h := congrArg (· • v) (mk_eq_of_rel (C := C) (q := q) (u := freeC (-1) * freeC (-(-1)))
      (v := 1) (.inl ⟨-1, rfl, rfl⟩))
    rw [map_mul, map_one, neg_neg, one_smul, mul_smul] at h
    rwa [show mk C q (freeC 1) • v = v from hv.2.1] at h
  have hker : J ≤ LinearMap.ker (LinearMap.toSpanSingleton _ W v) := Submodule.span_le.2 (by
    rintro _ ((⟨i, r, rfl⟩ | ⟨s, i, r, rfl⟩) | ⟨s, rfl⟩) <;>
      refine LinearMap.mem_ker.2 ?_ <;> rw [LinearMap.toSpanSingleton_apply]
    · exact hv.2.2.1 i r
    · rw [sub_smul, algebraMap_smul, hv.2.2.2, sub_self]
    · rw [sub_smul, one_smul, sub_eq_zero]
      rcases Int.units_eq_one_or s with rfl | rfl
      exacts [hv.2.1, hinv])
  have hF : J.liftQ _ hker (J.mkQ 1) = v := one_smul _ v
  have hmk : ∀ a, a • J.mkQ 1 = J.mkQ a := fun a => by rw [← map_smul, smul_eq_mul, mul_one]
  have hsub : ∀ {a b}, a - b ∈ J → a • J.mkQ 1 = b • J.mkQ 1 := fun {a b} h => by
    rw [hmk, hmk]
    exact (Submodule.Quotient.eq J).2 h
  refine ⟨⟨_, hF⟩, QuantumAffine.notMem_sSup_of_generates (Φ := Φ) ⟨fun h0 => hv.1 ?_, ?_,
    fun i r => ?_, fun s i r => ?_⟩ (eq_top_iff.2 fun w _ => ?_) hC hq⟩
  · rw [← hF, h0, map_zero]
  · rw [hsub (Submodule.subset_span (.inr ⟨1, rfl⟩)), one_smul]
  · rw [hmk]
    exact (Submodule.Quotient.mk_eq_zero J).2 (Submodule.subset_span (.inl (.inl ⟨i, r, rfl⟩)))
  · rw [hsub (Submodule.subset_span (.inl (.inr ⟨s, i, r, rfl⟩))), algebraMap_smul]
  · obtain ⟨a, rfl⟩ := J.mkQ_surjective w
    exact Submodule.mem_span_singleton.2 ⟨a, hmk a⟩

variable {wt : I → ℤ} {η : I → ℤ → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {e : Basis (List (I × ℤ)) ℂ V}

/-- The elements `φ^±` act on the empty word by numbers. -/
theorem exists_cartan_nil : ∃ Φ : ℤˣ → I → ℤ → ℂ,
    ∀ s i n, cartan C q wt η e s i n (e []) = Φ s i n • e [] := by
  have h : ∀ s i n, ∃ c : ℂ, cartan C q wt η e s i n (e []) = c • e [] := fun s i n => by
    have hmem := cartan_mem_subalgebra (C := C) (q := q) (wt := wt) (η := η) (e := e)
      (preserving (Submodule.span ℂ {e []})) (fun s i y hy => ?_) (fun i r y hy => ?_) s i n
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (hmem (e []) (Submodule.mem_span_singleton_self _))
      exact ⟨c, hc.symm⟩
    all_goals
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
    · rw [kOp_basis]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [imag, Basis.constr_basis, imagWord]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  choose Φ hΦ using h
  exact ⟨Φ, hΦ⟩

variable [Fintype I] [DecidableEq I] {Φ : ℤˣ → I → ℤ → ℂ}
  (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
  (hΦ : ∀ s i n, cartan C q wt η e s i n (e []) = Φ s i n • e [])

include hC hq hΦ in
/-- The universal highest weight module maps onto the words modulo the radical, and the kernel is
its largest proper submodule. -/
theorem exists_hom :
    ∃ F : QuantumAffine.VermaModule C q Φ →ₗ[ℂ] V ⧸ radical C q wt η e,
      F ((QuantumAffine.vermaIdeal C q Φ).mkQ 1) = vacBar C q wt η e ∧
      (∀ a z, F (a • z) = toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) a (F z)) ∧
      Function.Surjective F ∧ ∀ z, F z = 0 ↔ z ∈ QuantumAffine.radical C q Φ := by
  let _ : Module (QuantumGroup.QuantumAffine C q) (V ⧸ radical C q wt η e) :=
    Module.compHom _ (toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e)).toRingHom
  have hact : ∀ (a : QuantumGroup.QuantumAffine C q) (z : V ⧸ radical C q wt η e),
      a • z = toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) a z := fun a z => rfl
  have hst : IsScalarTower ℂ (QuantumGroup.QuantumAffine C q) (V ⧸ radical C q wt η e) :=
    ⟨fun c a z => by simp only [hact, map_smul, LinearMap.smul_apply]⟩
  have hv : IsHighestLWeightVectorOf C q (V ⧸ radical C q wt η e) Φ (vacBar C q wt η e) := by
    refine ⟨vacBar_ne_zero, by rw [hact, toEnd_cHalf, Module.End.one_apply], fun i r => ?_,
      fun s i n => ?_⟩
    · rw [hact, toEnd_x, if_pos rfl, vacBar, raiseBar_mk, raise_basis_nil]
      rfl
    · rw [hact, vacBar, toEnd_phi_apply, hΦ, Submodule.Quotient.mk_smul]
  have hs : IsSimpleModule (QuantumGroup.QuantumAffine C q) (V ⧸ radical C q wt η e) := by
    have : Nontrivial (V ⧸ radical C q wt η e) := ⟨⟨_, 0, vacBar_ne_zero⟩⟩
    refine (isSimpleModule_iff _ _).2 ⟨fun W => or_iff_not_imp_left.2 fun hW => ?_⟩
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hst : ∀ s j l, ∀ z ∈ W.restrictScalars ℂ,
        toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) (x C q s j l) z ∈
          W.restrictScalars ℂ := fun s j l z hz => hact _ z ▸ W.smul_mem _ hz
    have hvac := vacBar_mem_of_raise_stable (N := W.restrictScalars ℂ)
      (fun p a z hz => by simpa [toEnd_x] using hst 1 p a z hz) hz hz0
    exact (Submodule.restrictScalars_eq_top_iff _ _ _).1 (eq_top_of_lower_stable hvac
      fun j l z hz => by simpa [toEnd_x] using hst (-1) j l z hz)
  obtain ⟨⟨F, hF⟩, htop⟩ := exists_verma_hom hC hq hv
  have hsurj : Function.Surjective F := by
    refine F.surjective_or_eq_zero.resolve_right fun h => hv.1 ?_
    rw [← hF, h, LinearMap.zero_apply]
  have hco : IsCoatom (LinearMap.ker F) := isSimpleModule_iff_isCoatom.1
    (IsSimpleModule.congr (F.quotKerEquivOfSurjective hsurj))
  have hker : LinearMap.ker F = QuantumAffine.radical C q Φ :=
    (le_sSup hco.1).eq_or_lt.resolve_right fun h => htop
      ((hco.2 _ h : QuantumAffine.radical C q Φ = ⊤) ▸ Submodule.mem_top)
  exact ⟨F.restrictScalars ℂ, hF, fun a z => F.map_smul a z, hsurj, fun z => by
    rw [← hker]
    rfl⟩

include hC hq hΦ in
/-- **The lowering words modulo the radical are the irreducible highest weight module**: there is an
isomorphism that respects the action of the quantum affine algebra and sends the highest weight
vector to the class of the empty word. -/
theorem exists_equiv :
    ∃ f : QuantumAffine.IrreducibleModule C q Φ ≃ₗ[ℂ] V ⧸ radical C q wt η e,
      f ((QuantumAffine.radical C q Φ).mkQ ((QuantumAffine.vermaIdeal C q Φ).mkQ 1)) =
        vacBar C q wt η e ∧
      (∀ a z, f (a • z) = toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) a (f z)) ∧
      ∀ j l z, f (x C q (-1) j l • z) = lowerBar C q wt η e j l (f z) := by
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_hom hC hq hΦ
  let f : QuantumAffine.IrreducibleModule C q Φ ≃ₗ[ℂ] V ⧸ radical C q wt η e :=
    (Submodule.Quotient.restrictScalarsEquiv ℂ (QuantumAffine.radical C q Φ)).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ F.ker (Submodule.ext fun z => (h4 z).symm) ≪≫ₗ
        F.quotKerEquivOfSurjective h3
  have h5 : ∀ a z, f (a • z) = toEnd (C := C) (q := q) (wt := wt) (η := η) (e := e) a (f z) := by
    intro a z
    obtain ⟨z, rfl⟩ := (QuantumAffine.radical C q Φ).mkQ_surjective z
    exact h2 a z
  exact ⟨f, h1, h5, fun j l z => by rw [h5, toEnd_x, if_neg (by decide)]⟩

include hC hq hΦ in
/-- **The radicals agree**: a combination of words is in the radical of the word module exactly when
the corresponding combination of products of lowering generators sends the highest weight vector of
the universal module into the largest proper submodule. -/
theorem mem_radical_iff (y : V) : y ∈ radical C q wt η e ↔
    e.constr ℂ (fun w => (w.map fun a => x C q (-1) a.1 a.2).prod •
      (QuantumAffine.vermaIdeal C q Φ).mkQ 1) y ∈ QuantumAffine.radical C q Φ := by
  obtain ⟨F, h1, h2, -, h4⟩ := exists_hom hC hq hΦ
  rw [← h4, ← Submodule.Quotient.mk_eq_zero]
  refine iff_of_eq (congrArg (· = 0) ?_)
  refine LinearMap.congr_fun (f := (radical C q wt η e).mkQ) (g := F ∘ₗ e.constr ℂ _) ?_ y
  refine e.ext fun w => ?_
  rw [LinearMap.comp_apply, Basis.constr_basis]
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, one_smul, h1]; rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, h2, ← ih, toEnd_x, if_neg (by decide),
      ← lower_basis]
    rfl

end Published3.Links.LoweringWord
