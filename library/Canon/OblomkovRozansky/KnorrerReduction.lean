import Canon.OblomkovRozansky.KnorrerSlice

/-!
# The Knörrer reduction

The functor `Ψ` from the equivariant factorizations on `𝒳_2` to those on the reduced space
`𝔟 × G × 𝔫`.  A factorization is restricted to the points where `Ad_{g₁}⁻¹ X` is upper triangular
and pushed forward along the projection that forgets `Y₁`.

## Main definitions

* `FurtherTheory.knorrerReduction n`: the functor.

## Main results

* `FurtherTheory.homotopic_knorrerReduction`: homotopic maps have homotopic reductions.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-! ### The determinant of the normal bundle -/

/-- The coordinates on `𝔫`: the entries above the diagonal. -/
def strictBasis (n : ℕ) : Module.Basis (Root n 1) ℂ (strictUpper n) :=
  .ofEquivFun
    { toFun := fun A a => A.1 a.row a.col
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun i j => if h : i < j then f ⟨0, i, j, h⟩ else 0,
        fun i j h => dif_neg h.not_gt⟩
      left_inv := fun A => Subtype.ext (funext fun i => funext fun j => by
        by_cases h : i < j
        · exact dif_pos h
        · exact (dif_neg h).trans (A.2 i j (not_lt.1 h)).symm)
      right_inv := fun f => funext fun a => (dif_pos a.row_lt_col).trans
        (congrArg f (Root.ext' (Subsingleton.elim _ _) rfl rfl)) }

theorem coe_strictBasis (a : Root n 1) : (strictBasis n a).1 = Matrix.single a.row a.col 1 := by
  have h : strictBasis n a = ⟨Matrix.single a.row a.col 1, fun i j h =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun e => h.not_gt (e.1 ▸ e.2 ▸ a.row_lt_col)⟩ := by
    refine (strictBasis n).equivFun.injective (funext fun c => ?_)
    rw [Module.Basis.equivFun_self]
    show _ = Matrix.single a.row a.col (1 : ℂ) c.row c.col
    by_cases h : a = c
    · subst h
      simp
    · rw [if_neg h, Matrix.single_apply_of_ne]
      exact fun e => h (Root.ext' (Subsingleton.elim _ _) e.1 e.2)
  rw [h]

/-- The determinant of the conjugation of `𝔫` by a matrix of the Borel subgroup. -/
theorem det_strictConj (b : borelSubgroup n) : LinearMap.det (strictConj n b) =
    ∏ a : Root n 1, (b : GL (Fin n) ℂ).val a.row a.row *
      ((b : GL (Fin n) ℂ)⁻¹).val a.col a.col := by
  set M := LinearMap.toMatrix (strictBasis n) (strictBasis n) (strictConj n b) with hMdef
  have hM : ∀ a c : Root n 1, M a c = (b : GL (Fin n) ℂ).val a.row c.row *
      ((b : GL (Fin n) ℂ)⁻¹).val c.col a.col := fun a c => by
    rw [hMdef, LinearMap.toMatrix_apply]
    show (strictConj n b (strictBasis n c)).1 a.row a.col = _
    rw [coe_strictConj, coe_strictBasis, Matrix.mul_single_eq_updateCol_zero]
    simp [Matrix.mul_apply, Matrix.updateCol_apply]
  rw [← LinearMap.det_toMatrix (strictBasis n), ← hMdef]
  let e : Root n 1 → Fin n ×ₗ (Fin n)ᵒᵈ := fun a => toLex (a.row, OrderDual.toDual a.col)
  have he : Function.Injective e := fun a c h => by
    have h' := Prod.ext_iff.1 (toLex.injective h)
    exact Root.ext' (Subsingleton.elim _ _) h'.1 (OrderDual.toDual.injective h'.2)
  have ht : M.BlockTriangular e := fun a c hac => by
    rw [hM, mul_eq_zero]
    rcases Prod.Lex.toLex_lt_toLex.1 hac with hlt | ⟨-, hlt⟩
    · exact Or.inl (b.2 hlt)
    · exact Or.inr (b⁻¹.2 hlt)
  rw [ht.det, Finset.prod_image he.injOn]
  refine Finset.prod_congr rfl fun a _ => ?_
  have : Subsingleton {c // e c = e a} := ⟨fun x y => Subtype.ext (he (x.2.trans y.2.symm))⟩
  rw [det_eq_elem_of_subsingleton _ ⟨a, rfl⟩]
  exact hM a a

/-- The character of `B² × T_sc` on the determinant of the normal bundle of the slice, in degree
`dim 𝔫`: the entries of `Ad_{g₁}⁻¹ X` below the diagonal are dual to `𝔫`, and `T_sc` scales `X`. -/
def topCharacter (n : ℕ) : EquivGroup Unit n 2 →* ℂ where
  toFun h := LinearMap.det (strictConj n (h.2.1 0)⁻¹) *
    (((h.2.2.1 ^ 2 * h.2.2.2)⁻¹ ^ Module.finrank ℂ (strictUpper n) : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, _root_.mul_inv_rev, map_mul,
      Units.val_mul, mul_pow]
    ring

theorem topCharacter_apply (h : EquivGroup Unit n 2) : topCharacter n h =
    LinearMap.det (strictConj n (h.2.1 0)⁻¹) *
      (((h.2.2.1 ^ 2 * h.2.2.2)⁻¹ ^ Module.finrank ℂ (strictUpper n) : ℂˣ) : ℂ) :=
  rfl

theorem topCharacter_rootSubgroup (a : Root n 2) (t : ℂ) :
    topCharacter n (rootSubgroup a t) = 1 := by
  have hd : ∀ k, ((rootSubgroup (G := Unit) a t).2.1 0 : GL (Fin n) ℂ).val k k = 1 := fun k => by
    have hne : ¬(a.row = k ∧ a.col = k) := fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
    by_cases hc : (0 : Fin 2) = a.copy <;> simp [rootSubgroup, hc, transvection, hne]
  have hd' : ∀ k, (((rootSubgroup (G := Unit) a t).2.1 0 : GL (Fin n) ℂ)⁻¹).val k k = 1 :=
    fun k => by simpa [hd] using borel_diag_mul_inv ((rootSubgroup (G := Unit) a t).2.1 0) k
  rw [topCharacter_apply, det_strictConj, Subgroup.coe_inv, inv_inv]
  simp only [hd, hd']
  simp [rootSubgroup]

theorem topCharacter_mem : ⇑(topCharacter n) ∈ equivGroupRing unitFunctions n 2 := by
  set E := equivGroupRing unitFunctions n 2
  have hb : ∀ i j, (fun h : EquivGroup Unit n 2 => (h.2.1 0 : GL (Fin n) ℂ).val i j) ∈ E :=
    fun i j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩)))
  have hb' : ∀ i j, (fun h : EquivGroup Unit n 2 => ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val i j) ∈ E :=
    fun i j => inv_mem_equivGroupRing (fun _ _ => Algebra.mem_top) (hb i j)
  have hl : (fun h : EquivGroup Unit n 2 => (h.2.2.1 : ℂ)⁻¹) ∈ E :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm : (fun h : EquivGroup Unit n 2 => (h.2.2.2 : ℂ)⁻¹) ∈ E :=
    Algebra.subset_adjoin (Or.inr (by simp))
  convert mul_mem (Subalgebra.prod_mem E (t := Finset.univ) fun (a : Root n 1) _ =>
    mul_mem (hb' a.row a.row) (hb a.col a.col)) (pow_mem
      (mul_mem hm (pow_mem hl 2)) (Module.finrank ℂ (strictUpper n)))
    using 1
  funext h
  simp [topCharacter_apply, det_strictConj, Finset.prod_apply]

/-! ### Factorizations -/

variable (X Y : MixedFactorization (configurationSpace n 2) (potential n))

/-- The action of `B² × T_sc` on the values over the slice, twisted by the determinant of the normal
bundle. -/
def twistedRep : Representation ℂ (EquivGroup Unit n 2) X.carrier where
  toFun h := topCharacter n h • X.rep (sliceHom n h)
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

theorem twistedRep_apply (h : EquivGroup Unit n 2) (w : X.carrier) :
    twistedRep X h w = topCharacter n h • X.rep (sliceHom n h) w :=
  rfl

theorem isRationalRep_twistedRep : IsRationalRep unitFunctions (twistedRep X) := fun w =>
  smul_mem_regularMaps topCharacter_mem
    (comp_mem_regularMaps (sliceHom n) (fun _ => comp_sliceHom_mem) (X.rational w))

theorem twistedRep_rootSubgroup (a : Root n 2) (t : ℂ) (w : X.carrier) :
    twistedRep X (rootSubgroup a t) w = X.rep (sliceHom n (rootSubgroup a t)) w := by
  simp [twistedRep_apply, topCharacter_rootSubgroup]

/-- The parity of the values, shifted by the degree of the determinant. -/
def twistedSign : X.carrier →ₗ[ℂ] X.carrier :=
  (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • X.sign

theorem twistedSign_twistedSign (w : X.carrier) : twistedSign X (twistedSign X w) = w := by
  simp [twistedSign, smul_smul, X.sign_sign, ← mul_pow]

theorem twistedSign_twistedRep (h : EquivGroup Unit n 2) (w : X.carrier) :
    twistedSign X (twistedRep X h w) = twistedRep X h (twistedSign X w) := by
  simp [twistedSign, twistedRep_apply, X.sign_rep, smul_smul, mul_comm]

variable {X Y}

/-- A field of degree `p` on `𝒳_2` gives one of degree `p` on the reduced space. -/
theorem isHomogeneous_sliceField {p : ℤ}
    {f : (configurationSpace n 2).Field X.carrier Y.carrier}
    (hf : (configurationSpace n 2).IsHomogeneous X.rep X.sign Y.rep Y.sign p f) :
    (reducedSpace n).IsHomogeneous (regularMapsRep (sliceFibre n) (twistedRep X))
      (fibreMap (twistedSign X)) (regularMapsRep (sliceFibre n) (twistedRep Y))
      (fibreMap (twistedSign Y)) p (sliceField f hf.regular) where
  regular T u := codRestrict_mem_regularMaps (f := fun r => (sliceField f hf.regular T r u).1)
    (curry_vec_mem_regularMaps (f := fun q : (reducedSpace n).Point × (sliceFibre n).Point =>
      f T (slicePoint q.1 q.2) (u.1 q.2)) (regularMaps_induction
        (P := fun u => (fun q : (reducedSpace n).Point × (sliceFibre n).Point =>
          f T (slicePoint q.1 q.2) (u q.2)) ∈ regularMaps _ Y.carrier) u.2
        (fun a ha v => by
          simp only [map_smul]
          exact smul_mem_regularMaps (snd_mem_prodRing ha)
            (comp_mem_regularMaps _ (fun _ => comp_slicePoint_mem) (hf.regular T v)))
        fun u v hu hv => by simpa [Pi.add_def] using add_mem hu hv)) _
  parity T r u := Subtype.ext (funext fun A => by
    show twistedSign Y (f T (slicePoint r A) (u.1 A)) =
      (-1 : ℂ) ^ (p + T.card) • f T (slicePoint r A) (twistedSign X (u.1 A))
    rw [twistedSign, twistedSign, LinearMap.smul_apply, LinearMap.smul_apply, hf.parity, map_smul,
      smul_comm])
  equivariant s T r u := Subtype.ext (funext fun A => by
    set h := strongIncl Unit n 2 s with hh
    have e : slicePoint (h • r) A = strongIncl (GL (Fin n) ℂ) n 2 (sliceStrong n s) •
        slicePoint r (h⁻¹ • A) := by
      rw [← sliceHom_strongIncl, ← hh, ← slicePoint_smul, smul_inv_smul]
    show f T (slicePoint (h • r) A) (twistedRep X h (u.1 (h⁻¹ • A))) =
      ((monomialWeight Unit T s : ℂ) * (s.2.2.2 : ℂ) ^ p) •
        twistedRep Y h (f T (slicePoint r (h⁻¹ • A)) (u.1 (h⁻¹ • A)))
    rw [e, twistedRep_apply, twistedRep_apply, map_smul, hh, sliceHom_strongIncl, hf.equivariant,
      monomialWeight_sliceStrong, smul_comm]
    rfl)

/-- A constant form on the reduced space comes from a form on `𝒳_2` that is fixed by `G`. -/
theorem exists_isSliceForm (u : fibreMaps n X.carrier) :
    ∃ M ∈ (configurationSpace n 2).cochains X.carrier,
      (∀ T g, (configurationSpace n 2).mapRep X.rep (groupIncl g) (M T) = M T) ∧
        IsSliceForm (Forms.single ∅ fun _ => u) M := by
  obtain ⟨f, hf, hfix, hu⟩ := exists_lift_slicePoint X.rational u
  refine ⟨Forms.single ∅ f, single_mem_cochains _ hf, fun T g => ?_, fun T r A => ?_⟩
  · by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self, hfix]
    · rw [Forms.single_apply_ne hT, map_zero]
  · by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self, Forms.single_apply_self, hu]
    · rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]
      rfl

section Total

variable {M : Finset (Root n 2) → (configurationSpace n 2).Point → X.carrier}
  {m : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n X.carrier}

theorem mapRep_act {p : ℤ} {f : (configurationSpace n 2).Field X.carrier Y.carrier}
    (hf : (configurationSpace n 2).IsHomogeneous X.rep X.sign Y.rep Y.sign p f)
    (hfix : ∀ T g, (configurationSpace n 2).mapRep X.rep (groupIncl g) (M T) = M T)
    (T : Finset (Root n 2)) (g : GL (Fin n) ℂ) :
    (configurationSpace n 2).mapRep Y.rep (groupIncl g)
        ((configurationSpace n 2).act X.sign Y.sign f M T) =
      (configurationSpace n 2).act X.sign Y.sign f M T := by
  have e := act_formRep (g, 1, 1) X.sign_sign hf M
  rw [show (configurationSpace n 2).formRep X.rep (g, 1, 1) M = M from
    funext fun T => (formRep_groupIncl X.rep g T M).trans (hfix T g)] at e
  have e' := congrFun e T
  rw [Pi.smul_apply, formRep_groupIncl] at e'
  simpa using e'.symm

theorem mapRep_total (hM : M ∈ (configurationSpace n 2).cochains X.carrier)
    (hfix : ∀ T g, (configurationSpace n 2).mapRep X.rep (groupIncl g) (M T) = M T)
    (T : Finset (Root n 2)) (g : GL (Fin n) ℂ) :
    (configurationSpace n 2).mapRep X.rep (groupIncl g) (X.total M T) = X.total M T := by
  have e := ceOn_formRep (g, 1, 1) X.rational Finset.univ hM
  rw [show (configurationSpace n 2).formRep X.rep (g, 1, 1) M = M from
    funext fun T => (formRep_groupIncl X.rep g T M).trans (hfix T g)] at e
  have e' := congrFun e T
  rw [Pi.smul_apply, formRep_groupIncl] at e'
  rw [show X.total M T = (configurationSpace n 2).ceOn X.rep Finset.univ M T +
    (configurationSpace n 2).act X.sign X.sign X.diff M T from rfl, map_add,
    mapRep_act X.homogeneous hfix]
  exact congrArg (· + _) (by simpa using e'.symm)

/-- The total operators correspond. -/
theorem IsSliceForm.total (h : IsSliceForm m M)
    (hM : M ∈ (configurationSpace n 2).cochains X.carrier)
    (hfix : ∀ T g, (configurationSpace n 2).mapRep X.rep (groupIncl g) (M T) = M T) :
    IsSliceForm ((reducedSpace n).totalOp (regularMapsRep (sliceFibre n) (twistedRep X))
      (fibreMap (twistedSign X)) (sliceField X.diff X.homogeneous.regular) m) (X.total M) :=
  fun T r A => congrArg₂ (· + ·)
    (h.ce X.rational (isRationalRep_twistedRep X) (twistedRep_rootSubgroup X) hM hfix T r A)
    (h.act (by rw [← mul_pow]; simp) X.homogeneous.regular T r A)

end Total

variable (X) in
/-- The reduction of a factorization. -/
def knorrerReductionObj :
    MixedFactorization (reducedSpace n) fun r => -reducedPotential n r where
  carrier := fibreMaps n X.carrier
  rep := regularMapsRep (sliceFibre n) (twistedRep X)
  rational := isRationalRep_regularMapsRep (sliceFibre n) (isRationalRep_twistedRep X)
  sign := fibreMap (twistedSign X)
  sign_sign u := Subtype.ext (funext fun A => twistedSign_twistedSign X (u.1 A))
  sign_rep h u := Subtype.ext (funext fun A => twistedSign_twistedRep X h (u.1 (h⁻¹ • A)))
  diff := sliceField X.diff X.homogeneous.regular
  homogeneous := isHomogeneous_sliceField X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hrep, hsign, hd⟩ := X.filtered
    refine ⟨N, fun k => ⨅ A, (Φ k).comap ((LinearMap.proj A).comp (Submodule.subtype _)),
      ?_, ?_, fun i j hij => iInf_mono fun A => Submodule.comap_mono (ha hij), ?_, ?_, ?_⟩
    · simp [h0]
    · refine eq_bot_iff.2 fun u hu => Subtype.ext (funext fun A => ?_)
      simpa [hN] using (Submodule.mem_iInf _).1 hu A
    · exact fun k h u hu => (Submodule.mem_iInf _).2 fun A =>
        Submodule.smul_mem _ _ (hrep k _ _ ((Submodule.mem_iInf _).1 hu (h⁻¹ • A)))
    · exact fun k u hu => (Submodule.mem_iInf _).2 fun A =>
        Submodule.smul_mem _ _ (hsign k _ ((Submodule.mem_iInf _).1 hu A))
    · exact fun T hT r k u hu => (Submodule.mem_iInf _).2 fun A =>
        hd T hT _ k _ ((Submodule.mem_iInf _).1 hu A)
  total_total := EquivariantFactorization.total_total_of_const
    (isRationalRep_regularMapsRep (sliceFibre n) (isRationalRep_twistedRep X))
    (fun u => Subtype.ext (funext fun A => twistedSign_twistedSign X (u.1 A)))
    (isHomogeneous_sliceField X.homogeneous).regular
    (isHomogeneous_sliceField X.homogeneous).parity fun u => by
      obtain ⟨M, hM, hfix, h⟩ := exists_isSliceForm (X := X) u
      funext T r
      refine Subtype.ext (funext fun A => ?_)
      rw [(h.total hM hfix).total (X.total_mem_cochains hM) (mapRep_total hM hfix) T r A,
        show X.total (X.total M) = _ from X.total_total M hM]
      show potential n (slicePoint r A) • M T (slicePoint r A) = _
      rw [potential_slicePoint, ← h]
      rfl

/-- The actions of a homogeneous field correspond. -/
theorem IsSliceForm.actHomogeneous {p : ℤ}
    {f : (configurationSpace n 2).Field X.carrier Y.carrier}
    (hf : (configurationSpace n 2).IsHomogeneous X.rep X.sign Y.rep Y.sign p f)
    {M : Finset (Root n 2) → (configurationSpace n 2).Point → X.carrier}
    {m : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n X.carrier}
    (h : IsSliceForm m M) :
    IsSliceForm ((reducedSpace n).act (knorrerReductionObj X).sign (knorrerReductionObj Y).sign
      (sliceField f hf.regular) m) ((configurationSpace n 2).act X.sign Y.sign f M) :=
  h.act (by rw [← mul_pow]; simp) hf.regular

/-- The reduction of a map of factorizations. -/
def knorrerReductionMap (f : X ⟶ Y) : knorrerReductionObj X ⟶ knorrerReductionObj Y where
  field := sliceField f.field f.homogeneous.regular
  homogeneous := isHomogeneous_sliceField f.homogeneous
  comm := EquivariantFactorization.comm_of_const (knorrerReductionObj X).rational
    (knorrerReductionObj Y).rational (knorrerReductionObj X).sign_sign
    (knorrerReductionObj Y).sign_sign (isHomogeneous_sliceField f.homogeneous).regular
    (isHomogeneous_sliceField f.homogeneous).parity (knorrerReductionObj X).homogeneous.parity
    (knorrerReductionObj Y).homogeneous.parity fun u => by
      obtain ⟨M, hM, hfix, h⟩ := exists_isSliceForm (X := X) u
      have h₁ := (h.total hM hfix).actHomogeneous f.homogeneous
      rw [f.comm M hM] at h₁
      exact h₁.unique ((h.actHomogeneous f.homogeneous).total
        (act_mem_cochains f.homogeneous.regular hM) (mapRep_act f.homogeneous hfix))

/-- The functor `Ψ` from the factorizations of `W` on `𝒳_2` to the factorizations of `-W̄` on the
reduced space `𝔟 × G × 𝔫`: restriction to the points where `Ad_{g₁}⁻¹ X` is upper triangular, then
push-forward along the projection `π_y`, which forgets `Y₁`.

By the action of `G` it is enough to know a factorization where `g₁ = 1`.  Over a point `(X, g, Y)`
of the reduced space these are the points `(X, 1, A, g, Y)` for `A` in `𝔫`.  So if `M` is the space
of values of a factorization, that of its reduction is the space of regular maps from `𝔫` to `M`, on
which the differential acts pointwise.  Homotopic maps have homotopic reductions.

See more: oblomkov-rozansky-knot-homology-sheaves p.50; the functor `Ψ`
See more: oblomkov-rozansky-knot-homology-sheaves p.49; the projection `π_y`
See more: oblomkov-rozansky-knot-homology-sheaves p.48; the slice
Convention: `G` is divided out by the slice `g₁ = 1` of p.48, where `W` is `-W̄`. The restriction is the one adjoint to the push-forward of p.44: the pullback, twisted by the determinant of the normal bundle in degree `dim 𝔫`. So `Ψ ∘ Φ = 1`, as p.50 says. -/
def knorrerReduction (n : ℕ) : MixedFactorization (configurationSpace n 2) (potential n) ⥤
    MixedFactorization (reducedSpace n) fun r => -reducedPotential n r where
  obj := knorrerReductionObj
  map := knorrerReductionMap
  map_id X := EquivariantFactorization.Hom.ext (by
    funext T r
    refine LinearMap.ext fun u => Subtype.ext (funext fun A => ?_)
    show (configurationSpace n 2).idField X.carrier T (slicePoint r A) (u.1 A) =
      ((reducedSpace n).idField (fibreMaps n X.carrier) T r u).1 A
    by_cases hT : T = ∅
    · rw [hT, idField, idField, Forms.single_apply_self, Forms.single_apply_self]
      rfl
    · rw [idField, idField, Forms.single_apply_ne hT, Forms.single_apply_ne hT]
      rfl)
  map_comp {X Y Z} f g := EquivariantFactorization.Hom.ext (by
    refine field_ext_of_const (σ := (knorrerReductionObj X).sign)
      (σ' := (knorrerReductionObj Z).sign) fun u => ?_
    obtain ⟨M, -, -, h⟩ := exists_isSliceForm (X := X) u
    have h₁ := h.actHomogeneous (f ≫ g).homogeneous
    have h₂ := (h.actHomogeneous f.homogeneous).actHomogeneous g.homogeneous
    rw [show (configurationSpace n 2).act X.sign Z.sign (f ≫ g).field M = _ from
      act_compField Y.sign_sign g.field f.field M] at h₁
    refine (h₁.unique h₂).trans ?_
    exact (act_compField (knorrerReductionObj Y).sign_sign _ _ _).symm)

/-- Homotopic maps have homotopic reductions. -/
theorem homotopic_knorrerReduction {f g : X ⟶ Y} (hfg : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic ((knorrerReduction n).map f)
      ((knorrerReduction n).map g) := by
  obtain ⟨k, hk, e⟩ := hfg
  have hfg' := f.homogeneous.add g.homogeneous.neg
  rw [← sub_eq_add_neg] at hfg'
  refine ⟨sliceField k hk.regular, isHomogeneous_sliceField hk, fun m hm => ?_⟩
  show (reducedSpace n).act (knorrerReductionObj X).sign (knorrerReductionObj Y).sign
    (sliceField (f.field - g.field) hfg'.regular) m = _
  refine EquivariantFactorization.homotopy_of_const (knorrerReductionObj X).rational
    (knorrerReductionObj Y).rational (knorrerReductionObj X).sign_sign
    (knorrerReductionObj Y).sign_sign (isHomogeneous_sliceField hfg').parity
    (isHomogeneous_sliceField hk).regular
    (isHomogeneous_sliceField hk).parity (knorrerReductionObj X).homogeneous.parity
    (knorrerReductionObj Y).homogeneous.parity (fun u => ?_) m hm
  obtain ⟨M, hM, hfix, h⟩ := exists_isSliceForm (X := X) u
  have h₁ := h.actHomogeneous hfg'
  rw [e M hM] at h₁
  refine h₁.unique fun T r A => congrArg₂ (· + ·)
    (((h.actHomogeneous hk).total (act_mem_cochains hk.regular hM) (mapRep_act hk hfix)) T r A)
    (((h.total hM hfix).actHomogeneous hk) T r A)

end FurtherTheory
