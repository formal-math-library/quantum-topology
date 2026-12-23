/-
Self-adjoint endofunctors with the same graph and the same numbers on the edges correspond.
-/
import Canon.Lemmas.Ostrik.EdgeData
import Canon.Lemmas.Semisimple.AdditiveExtension

/-!
# Comparison of self-adjoint endofunctors along a functor

Let `L : I → M` and `L' : I → N` be families as in `Canon.Lemmas.Ostrik.EdgeData`, `Φ : M ⥤ N`
a linear functor with `Φ (L i) ≅ L' i`, and `F`, `F'` linear self-adjoint endofunctors of `M`
and `N` whose graphs are the same loopless graph without multiple edges. If the products of
their coefficients agree on every edge, there is an isomorphism `Φ ⋙ F' ≅ F ⋙ Φ` that carries
unit to unit and counit to counit.

* `TensorCat.Ostrik.EdgeBasis.map_incl_counit`: an inclusion followed by the counit.
* `TensorCat.Ostrik.EdgeBasis.exists_gauge`: rescaling factors for two sets of coefficients.
* `TensorCat.Ostrik.exists_natIso_unit_counit`: the isomorphism.
-/

universe w v u v' u' t

open CategoryTheory CategoryTheory.Semisimple

namespace TensorCat.Ostrik

namespace EdgeBasis

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {F : M ⥤ M} {I : Type t} [Fintype I] {L : I → M} {G : I → I → ℕ} (B : EdgeBasis k F L G)

/-- An inclusion followed by a projection to a different object vanishes. -/
theorem incl_proj_of_ne (o : HomOrthogonal L) (i : I) {j l : I} (h : j ≠ l) :
    B.incl i j ≫ B.proj i l = 0 :=
  o.eq_zero h _

/-- A projection is its multiplicity times itself. -/
theorem natCast_smul_proj (o : HomOrthogonal L) (i j : I) :
    (G i j : k) • B.proj i j = B.proj i j := by
  conv_rhs => rw [← Category.id_comp (B.proj i j), ← B.sum_proj_incl i, Preadditive.sum_comp,
    Finset.sum_eq_single j (fun l _ hl => by
      rw [Category.assoc, B.incl_proj_of_ne o i hl, Limits.comp_zero])
      (fun h => (h (Finset.mem_univ j)).elim)]
  rw [Category.assoc, B.incl_proj, Linear.comp_smul, Category.comp_id]

/-- An inclusion is its multiplicity times itself. -/
theorem natCast_smul_incl (o : HomOrthogonal L) (i j : I) :
    (G i j : k) • B.incl i j = B.incl i j := by
  conv_rhs => rw [← Category.comp_id (B.incl i j), ← B.sum_proj_incl i, Preadditive.comp_sum,
    Finset.sum_eq_single j (fun l _ hl => by
      rw [← Category.assoc, B.incl_proj_of_ne o i hl.symm, Limits.zero_comp])
      (fun h => (h (Finset.mem_univ j)).elim)]
  rw [← Category.assoc, B.incl_proj, Linear.smul_comp, Category.id_comp]

variable (hs : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i)) (adj : F ⊣ F)

/-- An inclusion followed by the counit is the coefficient times the projection of the opposite
edge. -/
theorem map_incl_counit (o : HomOrthogonal L) (i j : I) :
    F.map (B.incl i j) ≫ adj.counit.app (L i) = B.capCoeff hs adj i j • B.proj j i := by
  calc F.map (B.incl i j) ≫ adj.counit.app (L i)
      = ∑ l, B.proj j l ≫ B.incl j l ≫ F.map (B.incl i j) ≫ adj.counit.app (L i) := by
        simp only [← Category.assoc, ← Preadditive.sum_comp, B.sum_proj_incl, Category.id_comp]
    _ = B.proj j i ≫ B.incl j i ≫ F.map (B.incl i j) ≫ adj.counit.app (L i) := by
        refine Finset.sum_eq_single i (fun l _ hl => ?_) (fun h => (h (Finset.mem_univ i)).elim)
        rw [o.eq_zero hl (B.incl j l ≫ F.map (B.incl i j) ≫ adj.counit.app (L i)),
          Limits.comp_zero]
    _ = B.proj j i ≫ (B.capCoeff hs adj i j • 𝟙 (L i)) :=
        congrArg (B.proj j i ≫ ·) (scalar_smul_id hs i _).symm
    _ = _ := by rw [Linear.comp_smul, Category.comp_id]

end EdgeBasis

/-- Two pairs of cup and cap numbers on the edges of a loopless graph with the same products
differ by nonzero factors `c`. -/
theorem exists_gauge {k : Type w} [Field k] {I : Type t} [Fintype I] {G : I → I → ℕ}
    (hG : ∀ i j, G i j ≤ 1) (symm : ∀ i j, G i j = G j i) (loopless : ∀ i, G i i = 0)
    {p q p' q' : I → I → k} (hpq : ∀ i j, p i j * q j i = G i j)
    (hpq' : ∀ i j, p' i j * q' j i = G i j)
    (hr : ∀ i j, G i j ≠ 0 → p i j * q i j = p' i j * q' i j) :
    ∃ c : I → I → k, (∀ i j, c i j ≠ 0) ∧
      ∀ i j, G i j ≠ 0 → c i j * c j i * p' i j = p i j ∧ c i j * c j i * q i j = q' i j := by
  let e := Fintype.equivFin I
  have one : ∀ {i j}, G i j ≠ 0 → (G i j : k) = 1 := fun {i j} h => by
    rw [show G i j = 1 by have := hG i j; omega, Nat.cast_one]
  have ne : ∀ {i j}, G i j ≠ 0 → p i j ≠ 0 ∧ p' i j ≠ 0 := fun {i j} h =>
    ⟨left_ne_zero_of_mul (ne_of_eq_of_ne ((hpq i j).trans (one h)) one_ne_zero),
      left_ne_zero_of_mul (ne_of_eq_of_ne ((hpq' i j).trans (one h)) one_ne_zero)⟩
  refine ⟨fun i j => if G i j ≠ 0 ∧ e i < e j then p i j / p' i j else 1, fun i j => ?_,
    fun i j h => ?_⟩
  · dsimp only
    split_ifs with hij
    · exact div_ne_zero (ne hij.1).1 (ne hij.1).2
    · exact one_ne_zero
  have h' : G j i ≠ 0 := symm i j ▸ h
  have hij : i ≠ j := fun e => h (e ▸ loopless i)
  obtain ⟨hp, hp'⟩ := ne h
  obtain ⟨hp₂, hp₂'⟩ := ne h'
  have hq : q i j = (p j i)⁻¹ := eq_inv_of_mul_eq_one_right ((hpq j i).trans (one h'))
  have hq' : q' i j = (p' j i)⁻¹ := eq_inv_of_mul_eq_one_right ((hpq' j i).trans (one h'))
  have hs : p i j / p' i j = p j i / p' j i := by
    have := hr i j h
    rw [hq, hq'] at this
    field_simp at this ⊢
    exact this
  dsimp only
  rcases lt_or_gt_of_ne (fun h : e i = e j => hij (e.injective h)) with hlt | hlt
  · rw [if_pos ⟨h, hlt⟩, if_neg (fun hh => not_lt_of_gt hlt hh.2), mul_one]
    refine ⟨by field_simp, ?_⟩
    rw [hs, hq, hq']
    field_simp
  · rw [if_neg (fun hh => not_lt_of_gt hlt hh.2), if_pos ⟨h', hlt⟩, one_mul]
    refine ⟨?_, ?_⟩
    · rw [← hs]
      field_simp
    · rw [hq, hq']
      field_simp

section Comparison

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u'} [Category.{v'} N] [Preadditive N] [Linear k N]
  {F : M ⥤ M} [F.Additive] [F.Linear k] {F' : N ⥤ N} [F'.Additive] [F'.Linear k]
  {I : Type t} [Fintype I] {L : I → M} {L' : I → N} {G : I → I → ℕ}

/-- **Comparison of self-adjoint endofunctors**: with the same loopless simple graph and the same
products of the coefficients on every edge, they correspond along any linear functor matching
the families, compatibly with the units and the counits. -/
theorem exists_natIso_unit_counit (Φ : M ⥤ N) [Φ.Additive] [Φ.Linear k]
    (φ : ∀ i, Φ.obj (L i) ≅ L' i) (adj : F ⊣ F) (adj' : F' ⊣ F')
    (o : HomOrthogonal L) (hs : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i))
    (h0 : ∀ i, 𝟙 (L i) ≠ 0) (hd : ∀ Z : M, Nonempty (Decomposition L Z))
    (o' : HomOrthogonal L') (hs' : ∀ i (f : L' i ⟶ L' i), ∃ c : k, f = c • 𝟙 (L' i))
    (h0' : ∀ i, 𝟙 (L' i) ≠ 0) (B : EdgeBasis k F L G) (B' : EdgeBasis k F' L' G)
    (hG : ∀ i j, G i j ≤ 1) (symm : ∀ i j, G i j = G j i) (loopless : ∀ i, G i i = 0)
    (hr : ∀ i j, G i j ≠ 0 → B.cupCoeff hs adj i j * B.capCoeff hs adj i j =
      B'.cupCoeff hs' adj' i j * B'.capCoeff hs' adj' i j) :
    ∃ τ : Φ ⋙ F' ≅ F ⋙ Φ,
      (∀ m, adj'.unit.app (Φ.obj m) ≫ F'.map (τ.hom.app m) ≫ τ.hom.app (F.obj m) =
        Φ.map (adj.unit.app m)) ∧
      ∀ m, F'.map (τ.hom.app m) ≫ τ.hom.app (F.obj m) ≫ Φ.map (adj.counit.app m) =
        adj'.counit.app (Φ.obj m) := by
  classical
  have natη : ∀ {X Y : N} (f : X ⟶ Y),
      adj'.unit.app X ≫ F'.map (F'.map f) = f ≫ adj'.unit.app Y := fun f => adj'.unit_naturality f
  have natε : ∀ {X Y : N} (f : X ⟶ Y),
      F'.map (F'.map f) ≫ adj'.counit.app Y = adj'.counit.app X ≫ f :=
    fun f => adj'.counit_naturality f
  obtain ⟨c, hc, hcc⟩ := exists_gauge hG symm loopless
    (B.cupCoeff_mul_capCoeff hs adj o h0) (B'.cupCoeff_mul_capCoeff hs' adj' o' h0') hr
  let a : ∀ i, F'.obj (Φ.obj (L i)) ⟶ Φ.obj (F.obj (L i)) := fun i =>
    ∑ j, c i j • (F'.map (φ i).hom ≫ B'.proj i j ≫ (φ j).inv ≫ Φ.map (B.incl i j))
  let b : ∀ i, Φ.obj (F.obj (L i)) ⟶ F'.obj (Φ.obj (L i)) := fun i =>
    ∑ j, (c i j)⁻¹ • (Φ.map (B.proj i j) ≫ (φ j).hom ≫ B'.incl i j ≫ F'.map (φ i).inv)
  have hb : ∀ i, a i ≫ b i = 𝟙 _ := fun i => by
    calc a i ≫ b i = ∑ j, F'.map (φ i).hom ≫ ((G i j : k) • B'.proj i j) ≫ B'.incl i j ≫
          F'.map (φ i).inv := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Preadditive.comp_sum, Finset.sum_eq_single j]
          · simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul,
              ← Φ.map_comp_assoc, B.incl_proj, Φ.map_smul, Φ.map_id, Category.id_comp,
              Iso.inv_hom_id_assoc]
            rw [inv_mul_cancel_left₀ (hc i j)]
          · intro l _ hl
            simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc,
              ← Φ.map_comp_assoc, B.incl_proj_of_ne o i hl.symm, Φ.map_zero, Limits.zero_comp,
              Limits.comp_zero, smul_zero]
          · simp
      _ = F'.map (φ i).hom ≫ (∑ j, B'.proj i j ≫ B'.incl i j) ≫ F'.map (φ i).inv := by
          simp only [B'.natCast_smul_proj o', Preadditive.sum_comp, Preadditive.comp_sum,
            Category.assoc]
      _ = 𝟙 _ := by
          rw [B'.sum_proj_incl, Category.id_comp, ← F'.map_comp, Iso.hom_inv_id, F'.map_id]
  have hb' : ∀ i, b i ≫ a i = 𝟙 _ := fun i => by
    calc b i ≫ a i = ∑ j, Φ.map ((G i j : k) • B.proj i j) ≫ Φ.map (B.incl i j) := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Preadditive.comp_sum, Finset.sum_eq_single j]
          · simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul,
              ← F'.map_comp_assoc, Iso.inv_hom_id, F'.map_id, Category.id_comp,
              reassoc_of% B'.incl_proj i j, Iso.hom_inv_id_assoc, Φ.map_smul]
            rw [mul_inv_cancel_left₀ (hc i j)]
          · intro l _ hl
            simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc,
              ← F'.map_comp_assoc, Iso.inv_hom_id, F'.map_id, Category.id_comp,
              reassoc_of% B'.incl_proj_of_ne o' i hl.symm, Limits.zero_comp,
              Limits.comp_zero, smul_zero]
          · simp
      _ = 𝟙 _ := by
          simp only [B.natCast_smul_proj o, ← Φ.map_comp, ← Φ.map_sum, B.sum_proj_incl, Φ.map_id]
  obtain ⟨τ, hτ⟩ := exists_natIso_of_additive hd (Φ ⋙ F') (F ⋙ Φ)
    (fun i => ⟨a i, b i, hb i, hb' i⟩) fun {i i'} u => by
      by_cases h : i = i'
      · subst h
        obtain ⟨r, rfl⟩ := hs i u
        simp
      · simp [o.eq_zero h u]
  have hτ' : ∀ i, τ.hom.app (L i) = a i := hτ
  have step : ∀ i j, F'.map (Φ.map (B.incl i j)) ≫ τ.hom.app (F.obj (L i)) =
      a j ≫ Φ.map (F.map (B.incl i j)) := fun i j =>
    (τ.hom.naturality (B.incl i j)).trans (congrArg (· ≫ _) (hτ' j))
  have expand : ∀ i, F'.map (τ.hom.app (L i)) ≫ τ.hom.app (F.obj (L i)) =
      ∑ j, ∑ l, (c i j * c j l) • (F'.map (F'.map (φ i).hom) ≫ F'.map (B'.proj i j) ≫
        B'.proj j l ≫ (φ l).inv ≫ Φ.map (B.incl j l ≫ F.map (B.incl i j))) := fun i => by
    simp only [hτ', a, F'.map_sum, Preadditive.sum_comp, F'.map_smul, Linear.smul_comp,
      F'.map_comp, Category.assoc, step, Preadditive.comp_sum, Linear.comp_smul,
      Finset.smul_sum, smul_smul, Φ.map_comp]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← F'.map_comp_assoc (φ j).inv, Iso.inv_hom_id, F'.map_id, Category.id_comp]
  have hunit : ∀ i, adj'.unit.app (Φ.obj (L i)) ≫ F'.map (τ.hom.app (L i)) ≫
      τ.hom.app (F.obj (L i)) = Φ.map (adj.unit.app (L i)) := fun i => by
    have hη : adj.unit.app (L i) =
        ∑ j, B.cupCoeff hs adj i j • (B.incl j i ≫ F.map (B.incl i j)) := by
      simp only [← Linear.smul_comp, ← B.unit_map_proj hs adj o, Category.assoc, ← F.map_comp,
        ← Preadditive.comp_sum, ← F.map_sum, B.sum_proj_incl, F.map_id]
      exact (Category.comp_id _).symm
    rw [expand, hη, Φ.map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [Linear.comp_smul, reassoc_of% natη (φ i).hom, reassoc_of% B'.unit_map_proj hs' adj' o' i j]
      simp only [Linear.smul_comp, Linear.comp_smul, reassoc_of% B'.incl_proj j i, smul_smul,
        Category.id_comp, Iso.hom_inv_id_assoc, Φ.map_smul]
      by_cases h : G i j = 0
      · have h0 : B.incl i j = 0 := by rw [← B.natCast_smul_incl o i j, h, Nat.cast_zero, zero_smul]
        simp [h0]
      · rw [show (G j i : k) = 1 by
          rw [show G j i = 1 by have := hG j i; have := symm i j; omega, Nat.cast_one], mul_one,
          (hcc i j h).1]
    · intro l _ hl
      rw [Linear.comp_smul, reassoc_of% natη (φ i).hom,
        reassoc_of% B'.unit_map_proj hs' adj' o' i j]
      simp [reassoc_of% B'.incl_proj_of_ne o' j hl.symm]
    · simp
  have hcounit : ∀ i, F'.map (τ.hom.app (L i)) ≫ τ.hom.app (F.obj (L i)) ≫
      Φ.map (adj.counit.app (L i)) = adj'.counit.app (Φ.obj (L i)) := fun i => by
    have hε : adj'.counit.app (Φ.obj (L i)) = ∑ j, B'.capCoeff hs' adj' i j •
        (F'.map (F'.map (φ i).hom) ≫ F'.map (B'.proj i j) ≫ B'.proj j i ≫ (φ i).inv) := by
      have h : adj'.counit.app (L' i) =
          ∑ j, B'.capCoeff hs' adj' i j • (F'.map (B'.proj i j) ≫ B'.proj j i) := by
        simp only [← Linear.comp_smul, ← B'.map_incl_counit hs' adj' o', ← Category.assoc,
          ← F'.map_comp, ← Preadditive.sum_comp, ← F'.map_sum, B'.sum_proj_incl, F'.map_id]
        exact (Category.id_comp _).symm
      calc adj'.counit.app (Φ.obj (L i))
          = F'.map (F'.map (φ i).hom) ≫ adj'.counit.app (L' i) ≫ (φ i).inv := by
            rw [reassoc_of% natε (φ i).hom, Iso.hom_inv_id, Category.comp_id]
        _ = _ := by
            simp only [h, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
              Linear.comp_smul, Category.assoc]
    rw [reassoc_of% expand i, hε, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · simp only [Linear.smul_comp, Category.assoc, ← Φ.map_comp, B.map_incl_counit hs adj o,
        Linear.comp_smul, B.incl_proj, smul_smul, Φ.map_smul, Φ.map_id, Category.comp_id]
      by_cases h : G i j = 0
      · have h0 : B'.proj i j = 0 := by
          rw [← B'.natCast_smul_proj o' i j, h, Nat.cast_zero, zero_smul]
        simp [h0]
      · rw [show (G j i : k) = 1 by
          rw [show G j i = 1 by have := hG j i; have := symm i j; omega, Nat.cast_one], mul_one,
          (hcc i j h).2]
    · intro l _ hl
      simp only [Linear.smul_comp, Category.assoc, ← Φ.map_comp, B.map_incl_counit hs adj o,
        Linear.comp_smul, B.incl_proj_of_ne o j hl, Φ.map_zero, Limits.comp_zero, smul_zero]
    · simp
  refine ⟨τ, fun m => ?_, fun m => ?_⟩
  · obtain ⟨D⟩ := hd m
    refine D.hom_ext_of_map_ι (P := Φ) fun j => ?_
    rw [← Φ.map_comp, ← adj.unit_naturality, Φ.map_comp, ← hunit, Category.assoc, Category.assoc,
      ← reassoc_of% natη (Φ.map (D.ι j)), ← F'.map_comp_assoc]
    have n₁ : F'.map (Φ.map (D.ι j)) ≫ τ.hom.app m = τ.hom.app (L (D.idx j)) ≫
        Φ.map (F.map (D.ι j)) := τ.hom.naturality (D.ι j)
    have n₂ : F'.map (Φ.map (F.map (D.ι j))) ≫ τ.hom.app (F.obj m) =
        τ.hom.app (F.obj (L (D.idx j))) ≫ Φ.map (F.map (F.map (D.ι j))) :=
      τ.hom.naturality (F.map (D.ι j))
    rw [n₁, F'.map_comp, Category.assoc, n₂]
  · obtain ⟨D⟩ := hd m
    refine D.hom_ext_of_map_ι (P := Φ ⋙ F' ⋙ F') fun j => ?_
    change F'.map (F'.map (Φ.map (D.ι j))) ≫ _ = F'.map (F'.map (Φ.map (D.ι j))) ≫ _
    have n₁ : F'.map (Φ.map (D.ι j)) ≫ τ.hom.app m = τ.hom.app (L (D.idx j)) ≫
        Φ.map (F.map (D.ι j)) := τ.hom.naturality (D.ι j)
    have n₂ : F'.map (Φ.map (F.map (D.ι j))) ≫ τ.hom.app (F.obj m) =
        τ.hom.app (F.obj (L (D.idx j))) ≫ Φ.map (F.map (F.map (D.ι j))) :=
      τ.hom.naturality (F.map (D.ι j))
    rw [← F'.map_comp_assoc, n₁, F'.map_comp_assoc, reassoc_of% n₂, ← Φ.map_comp,
      (adj.counit_naturality (D.ι j) :
        F.map (F.map (D.ι j)) ≫ adj.counit.app m = _ ≫ D.ι j), Φ.map_comp, reassoc_of% hcounit, natε]

end Comparison

end TensorCat.Ostrik
