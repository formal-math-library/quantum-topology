import Canon.Lemmas.MainEquivalence.Truncation.OpenParts

/-!
# Unions and intersections of open parts

Unions of open parts of a prestack over a field are open parts. Over an algebraically closed field,
a point over an algebra of finite type lies in the union of finitely many open parts as soon as the
points under it over the field do.

## Main results

* `DerivedGeometry.ClassicalPrestack.isOpenPart_unionPart`
* `DerivedGeometry.ClassicalPrestack.isOpenPart_iInf`
* `DerivedGeometry.ClassicalPrestack.isQuasiCompactPart_unionPart`
* `DerivedGeometry.ClassicalPrestack.exists_finset_unionPart`
-/

noncomputable section

universe u

open CategoryTheory

/-- If ideals generate the unit ideal of a field together, then one of them does. -/
theorem IsField.exists_eq_top {R ι : Type*} [CommRing R] (hR : IsField R) {I : ι → Ideal R}
    (h : ⨆ i, I i = ⊤) : ∃ i, I i = ⊤ := by
  have := Ring.isField_iff_isSimpleOrder_ideal.1 hR
  by_contra! h'
  have h0 : ⨆ i, I i = ⊥ := iSup_eq_bot.2 fun i ↦ (eq_bot_or_eq_top (I i)).resolve_right (h' i)
  exact bot_ne_top (h0.symm.trans h)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {ι : Type*} {U : ι → ObjectProperty X.obj}

/-- The point of a prestack over the residue field at a maximal ideal. -/
theorem exists_hom_of_isMaximal {x : X.obj} (M : Ideal (X.p.obj x)) [M.IsMaximal] :
    ∃ (y : X.obj) (f : x ⟶ y), IsField (X.p.obj y) ∧ Function.Surjective (X.p.map f).hom ∧
      M.map (X.p.map f).hom = ⊥ := by
  obtain ⟨y, f, e, hf⟩ := X.exists_lift_iso x (S := .of k (X.p.obj x ⧸ M))
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M))
  let e' : (X.p.obj x ⧸ M) ≃ₐ[k] X.p.obj y := CommAlgCat.algEquivOfIso e
  have hf' (a) : (X.p.map f).hom a = e' (Ideal.Quotient.mk M a) := by
    rw [hf]
    rfl
  refine ⟨y, f, e'.symm.toMulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient M).1 ‹_›), fun b ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e'.symm b)
    exact ⟨a, by rw [hf', ha, e'.apply_symm_apply]⟩
  · refine eq_bot_iff.2 (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
    exact (hf' a).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero])

/-- An ideal is the unit ideal if it is so over fields. -/
theorem eq_top_of_forall_hom {x : X.obj} {I : Ideal (X.p.obj x)}
    (h : ∀ (y : X.obj) (f : x ⟶ y), IsField (X.p.obj y) → Function.Surjective (X.p.map f).hom →
      I.map (X.p.map f).hom = ⊤) : I = ⊤ := by
  by_contra hI
  obtain ⟨M, _, hM⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨y, f, hy, hf, h0⟩ := X.exists_hom_of_isMaximal M
  have := hy.nontrivial
  exact top_ne_bot (bot_unique ((h y f hy hf).ge.trans ((Ideal.map_mono hM).trans h0.le)))

/-- **Unions of open parts are open.** -/
theorem isOpenPart_unionPart (hU : ∀ i, X.IsOpenPart (U i)) : X.IsOpenPart (X.unionPart U) where
  of_hom f hx z g := hx z (f ≫ g)
  exists_ideal x _ := by
    choose I hI using fun i ↦ (hU i).exists_ideal x
    refine ⟨⨆ i, I i, fun y f ↦ ⟨fun h ↦ eq_top_of_forall_hom fun z g hz _ ↦ ?_,
      fun h z g hz ↦ ?_⟩⟩
    · obtain ⟨i, hi⟩ := h z g hz
      rw [← map_comp_eq, Ideal.map_iSup]
      exact top_unique (((hI i z _).1 hi).ge.trans (le_iSup (fun i ↦ (I i).map _) i))
    · refine (hz.exists_eq_top ?_).imp fun i hi ↦ (hI i z (f ≫ g)).2 hi
      rw [← Ideal.map_iSup, map_comp_eq, h, Ideal.map_top]

/-- Intersections of finitely many open parts are open. -/
theorem isOpenPart_iInf [Finite ι] (hU : ∀ i, X.IsOpenPart (U i)) :
    X.IsOpenPart fun x ↦ ∀ i, U i x where
  of_hom f hx i := (hU i).of_hom f (hx i)
  exists_ideal x _ := by
    choose I hI using fun i ↦ (hU i).exists_ideal x
    have := Fintype.ofFinite ι
    refine ⟨∏ i, I i, fun y f ↦ ?_⟩
    simp only [hI _ y f]
    refine ⟨fun h ↦ ?_, fun h i ↦ top_unique (h.ge.trans (Ideal.map_mono
      (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i)))))⟩
    refine (map_prod (Ideal.mapHom (X.p.map f).hom.toRingHom) I _).trans ?_
    exact (Finset.prod_congr rfl fun i _ ↦ h i).trans (by simp)

/-- Unions of finitely many quasi-compact open parts are quasi-compact. -/
theorem isQuasiCompactPart_unionPart [Finite ι] (hU : ∀ i, X.IsOpenPart (U i))
    (h : ∀ i, X.IsQuasiCompactPart (U i)) : X.IsQuasiCompactPart (X.unionPart U) := by
  choose m a ha h using h
  let e : (Σ i, Fin (m i)) ≃ Fin (Nat.card (Σ i, Fin (m i))) := Finite.equivFin _
  refine ⟨_, fun j ↦ a _ (e.symm j).2, fun j ↦ ?_, fun x hx hx' ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := ha _ (e.symm j).2
    exact ⟨h₁, h₂, fun y f _ ↦ ⟨_, (hU _).of_hom f h₃⟩⟩
  · obtain ⟨i, hi⟩ := hx' x (𝟙 x) ((RingEquiv.ofBijective _ hx).symm.toMulEquiv.isField
      (Field.toIsField k))
    obtain ⟨j, hj⟩ := h i x hx hi
    obtain ⟨l, hl⟩ := e.symm.surjective ⟨i, j⟩
    exact ⟨l, by beta_reduce; rwa [hl]⟩

/-- **Finitely many open parts suffice**: a point over an algebra of finite type lies in the union
of finitely many open parts if the points under it over the ground field lie in open parts. -/
theorem exists_finset_unionPart [IsAlgClosed k] (hU : ∀ i, X.IsOpenPart (U i)) {x : X.obj}
    [Algebra.FiniteType k (X.p.obj x)]
    (h : ∀ (y : X.obj) (_ : x ⟶ y), Function.Bijective (algebraMap k (X.p.obj y)) → ∃ i, U i y) :
    ∃ s : Finset ι, X.unionPart (fun i : s ↦ U i) x := by
  choose I hI using fun i ↦ (hU i).exists_ideal x
  have h1 : ⨆ i, I i = ⊤ := eq_top_of_forall_hom fun y f hy hf ↦ by
    obtain ⟨i, hi⟩ := h y f (by
      have : Algebra.FiniteType k (X.p.obj y) := .of_surjective _ hf
      let := hy.toField
      have := finite_of_finite_type_of_isJacobsonRing k (X.p.obj y)
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral)
    rw [Ideal.map_iSup]
    exact top_unique (((hI i y f).1 hi).ge.trans (le_iSup (fun i ↦ (I i).map _) i))
  obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup I (m := 1) (h1 ▸ Submodule.mem_top)
  refine ⟨s, fun y f hy ↦ (hy.exists_eq_top (I := fun i : s ↦ (I i).map (X.p.map f).hom) ?_).imp
    fun i hi ↦ (hI i y f).2 hi⟩
  rw [← Ideal.map_iSup, iSup_subtype, (Ideal.eq_top_iff_one _).2 hs, Ideal.map_top]

end DerivedGeometry.ClassicalPrestack

end
