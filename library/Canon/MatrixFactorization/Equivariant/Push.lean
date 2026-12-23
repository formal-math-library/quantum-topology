import Canon.MatrixFactorization.Equivariant.FibreOperator
import Canon.MatrixFactorization.Equivariant.Tensor

/-!
# Derived quotient and push-forward along a projection

For a projection that forgets one copy `B` of the Borel subgroup, the Chevalley–Eilenberg forms
of that copy's unipotent radical, invariant under its torus, turn an equivariant factorization of
a pulled back potential into one on the target.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace.Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W}
  {ρ' : Representation ℂ (EquivGroup G n (ℓ + 1)) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}

/-- The action of a field descends along a projection. -/
theorem isFibreOperator_act {p : ℤ} {f : S'.Field W W'} (hσ : ∀ w, σ (σ w) = w)
    (hf : S'.IsHomogeneous ρ σ ρ' σ' p f) :
    P.IsFibreOperator ρ ρ' σ σ' p (S'.act σ σ' f) where
  mem _ hx := act_mem_cochains hf.regular hx
  add _ _ _ _ := act_add _ _ _
  smul _ _ _ := act_smul _ _ _
  weight s x _ := act_formRep s hσ hf x
  parity x _ := totalSign_act hσ hf.parity x
  linear α _ x _ := by
    rw [act_scalarMul hσ hf.parity]
    congr 1
    funext T z
    simp only [Forms.parityTwist]
    by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy P.toMorphism.copies)
    · obtain ⟨U, rfl⟩ := h
      rw [Morphism.comap, Morphism.comap, Forms.comap_apply_map, Forms.comap_apply_map,
        Finset.card_map]
      rfl
    · push Not at h
      rw [Morphism.comap, Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h,
        Forms.comap_apply_of_forall_ne _ _ h]
      simp

theorem pullRep_one :
    P.toMorphism.pullRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) = 1 :=
  MonoidHom.one_comp _

/-- The forgotten copy kills the scalar forms of the target. -/
theorem ceOn_copy_comap (α : Finset (Root n ℓ) → S.Point → ℂ) :
    S'.ceOn (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) {P.copy} (P.toMorphism.comap α) =
      0 := by
  rw [ceOn]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb' : b.copy ∉ Set.range P.toMorphism.copies := by
    rintro ⟨k, hk⟩
    exact Fin.succAbove_ne P.copy k (hk.trans (Finset.mem_singleton.1 (Finset.mem_filter.1 hb).2))
  have hb'' : b ∉ Set.range (Root.mapCopy P.toMorphism.copies) := by
    rintro ⟨a, rfl⟩
    exact hb' ⟨a.copy, rfl⟩
  have h := P.toMorphism.lieForm_comap_of_notMem
    (ρ := (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)) hb' α
  rw [P.pullRep_one] at h
  rw [h, bracketForm, Finset.sum_eq_zero fun j _ => ?_]
  · simp [Forms.ext]
  · rw [Morphism.comap, Forms.int_comap_of_notMem _ hb'']
    simp [Forms.ext]

theorem ceOn_univ_split (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)
    (x : Finset (Root n (ℓ + 1)) → S'.Point → W) :
    S'.ce ρ x = S'.ceOn ρ (Finset.univ.erase P.copy) x + S'.ceOn ρ {P.copy} x := by
  rw [ce, ceOn, ceOn, ceOn, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    by_cases h : a.copy = P.copy <;> simp [h]
  · rw [Finset.disjoint_filter]
    intro a _ h h'
    exact (Finset.mem_erase.1 h).1 (Finset.mem_singleton.1 h')

/-- The other copies act on the scalar forms of the target as there. -/
theorem ceOn_erase_comap {α : Finset (Root n ℓ) → S.Point → ℂ} (hα : α ∈ S.cochains ℂ) :
    S'.ceOn (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) (Finset.univ.erase P.copy)
        (P.toMorphism.comap α) =
      P.toMorphism.comap (S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α) := by
  have h := P.toMorphism.ce_comap (isRationalRep_trivial (R₀ := R₀)) hα
  rw [P.pullRep_one, P.ceOn_univ_split, P.ceOn_copy_comap, add_zero] at h
  exact h

/-- The differential of the forgotten copy descends along a projection. -/
theorem isFibreOperator_ceOn (hρ : IsRationalRep R₀ ρ) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) :
    P.IsFibreOperator ρ ρ σ σ 1 (S'.ceOn ρ {P.copy}) where
  mem _ hx := ceOn_mem_cochains hρ hx
  add _ _ hx hy := ceOn_add hρ hx hy
  smul c _ hx := ceOn_smul hρ c hx
  weight s x hx := by rw [zpow_one]; exact ceOn_formRep s hρ _ hx
  parity x hx := by rw [zpow_one, neg_smul, one_smul]; exact totalSign_ceOn hρ hσρ hx
  linear α hα x hx := by
    rw [ceOn_scalarMul hρ _ (P.toMorphism.comap_mem_cochains hα) hx, P.ceOn_copy_comap]
    simp only [Forms.scalarMul, Forms.zero_mul, zero_add, Forms.parityTwist_one]
    congr 1
    funext T z
    simp only [Forms.totalSign]
    by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy P.toMorphism.copies)
    · obtain ⟨U, rfl⟩ := h
      rw [Morphism.comap, Morphism.comap, Forms.comap_apply_map, Forms.comap_apply_map,
        Finset.card_map]
      rfl
    · push Not at h
      rw [Morphism.comap, Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h,
        Forms.comap_apply_of_forall_ne _ _ h]
      simp

/-- The differential of the forgotten copy plus the action of a differential. -/
theorem isFibreOperator_inner (hρ : IsRationalRep R₀ ρ) (hσ : ∀ w, σ (σ w) = w)
    (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) {d : S'.Field W W}
    (hd : S'.IsHomogeneous ρ σ ρ σ 1 d) :
    P.IsFibreOperator ρ ρ σ σ 1 fun x => S'.ceOn ρ {P.copy} x + S'.act σ σ d x := by
  have h₁ := P.isFibreOperator_ceOn hρ hσρ
  have h₂ := P.isFibreOperator_act hσ hd
  exact
    { mem := fun x hx => add_mem (h₁.mem x hx) (h₂.mem x hx)
      add := fun x y hx hy => by
        simp only [h₁.add x y hx hy, h₂.add x y hx hy]
        abel
      smul := fun c x hx => by simp only [h₁.smul c x hx, h₂.smul c x hx, smul_add]
      weight := fun s x hx => by
        simp only [h₁.weight s x hx, h₂.weight s x hx, formRep_add, smul_add]
      parity := fun x hx => by
        simp only [Forms.totalSign_add, h₁.parity x hx, h₂.parity x hx, smul_add]
      linear := fun α hα x hx => by
        simp only [h₁.linear α hα x hx, h₂.linear α hα x hx, Forms.scalarMul, Forms.mul_add] }

theorem rootSubgroup_outer (a : Root n ℓ) (t : ℂ) :
    rootSubgroup (Root.outer P.copy a) t = extendHom G n P.copy (rootSubgroup a t) :=
  (extendHom_rootSubgroup P.copy a t).symm

/-- On flattened constants the other copies act as on the target. -/
theorem ceOn_erase_fibreConst (hρ : IsRationalRep R₀ ρ) (w : P.fibreModule ρ) :
    S'.ceOn ρ (Finset.univ.erase P.copy) (P.fibreConst ρ w) =
      P.flattenFibre ρ (S.ce (P.fibreRep ρ) (Forms.single ∅ fun _ => w)) := by
  classical
  have he := Root.mapCopy_strictMono (n := n) (Fin.succAboveOrderEmb P.copy)
  rw [ce, ceOn_single_empty, ceOn,
    show P.flattenFibre ρ (∑ a ∈ Finset.univ.filter fun a : Root n ℓ =>
        a.copy ∈ (Finset.univ : Finset (Fin ℓ)),
        Forms.ext a (Forms.single ∅ (S.lie (P.fibreRep ρ) a fun _ => w))) = _ from
      map_sum (AddMonoidHom.mk' (P.flattenFibre ρ) (P.flattenFibre_add ρ)) _ _]
  rw [show (Finset.univ.filter fun a : Root n (ℓ + 1) => a.copy ∈ Finset.univ.erase P.copy) =
      (Finset.univ.filter fun a : Root n ℓ => a.copy ∈ (Finset.univ : Finset (Fin ℓ))).map
        (Root.outer P.copy) from ?_, Finset.sum_map]
  swap
  · ext c
    rcases Root.exists_outer_or_inner P.copy c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have ha : (Root.outer P.copy a).copy ≠ P.copy := Fin.succAbove_ne P.copy a.copy
      simp [ha]
    · have hb : (Root.inner P.copy b).copy = P.copy := rfl
      simp [hb, fun a : Root n ℓ => (Root.outer_ne_inner P.copy a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hbr : S'.bracketForm (Root.outer P.copy a) (P.fibreConst ρ w) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show Forms.int (Root.outer P.copy a) (P.fibreConst ρ w) = 0 from ?_]
    · simp [Forms.ext]
    funext T z
    simp only [Forms.int, Pi.zero_apply]
    split_ifs with h
    · rfl
    · obtain ⟨U, V, hUV⟩ : ∃ U V, Root.join P.copy U V = insert (Root.outer P.copy a) T :=
        ⟨_, _, Root.join_parts P.copy _⟩
      obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
      rw [← hUV, fibreConst_join, if_neg, smul_zero]
      intro hU
      have : Root.outer P.copy a ∈ Root.join P.copy U V := hUV ▸ Finset.mem_insert_self _ _
      simp [Root.outer_mem_join, hU] at this
  rw [hbr, sub_zero, Forms.ext, Forms.ext]
  show _ = P.flattenFibre ρ (Forms.scalarMul (Forms.single {a} fun _ => (1 : ℂ)) _)
  rw [P.flattenFibre_scalarMul, Morphism.comap, Forms.comap_single, Finset.map_singleton]
  congr 1
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  simp only [lieForm]
  by_cases hU : U = ∅
  · subst hU
    have hfix : P.fibreConst ρ w (Root.join P.copy ∅ V) = fun z => w.1 V (P.equiv z).2 := by
      funext z
      obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
      rw [fibreConst_join, if_pos rfl, Equiv.apply_symm_apply]
    obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
    rw [hfix, P.flatten_apply_join, Root.joinSign_empty, one_smul, Forms.single_apply_self]
    let L : (S.Point → P.fibreModule ρ) →ₗ[ℂ] (S'.Point → W) :=
      { toFun := fun g z => (g (P.equiv z).1).1 V (P.equiv z).2
        map_add' := fun g g' => rfl
        map_smul' := fun c g => rfl }
    have hL := curveDeriv_linearMap L (curve_mem (P.isRationalRep_fibreRep ρ hρ) a
      (const_mem_regularMaps (R := S.ring) w))
    have e : (fun t => S'.mapRep ρ (rootSubgroup (Root.outer P.copy a) t)
        fun z => w.1 V (P.equiv z).2) =
        fun t => L (S.mapRep (P.fibreRep ρ) (rootSubgroup a t) fun _ => w) := by
      funext t z
      show ρ _ (w.1 V (P.equiv (_⁻¹ • z)).2) =
        P.rawRep ρ (rootSubgroup a t) w.1 V (P.equiv z).2
      rw [rawRep_apply, P.equiv_smul, rootSubgroup_outer]
      simp [rootSubgroup]
    rw [lie, e, hL]
    simp [L, lie]
  · have hz : P.fibreConst ρ w (Root.join P.copy U V) = 0 := by
      funext z
      obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
      rw [fibreConst_join, if_neg hU]
      rfl
    obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
    rw [hz, lie_zero, P.flatten_apply_join, Forms.single_apply_ne hU]
    simp

/-- On flattened forms the other copies act as on the target. -/
theorem flatten_ce (hρ : IsRationalRep R₀ ρ)
    {m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ}
    (hm : m ∈ S.cochains (P.fibreModule ρ)) :
    P.flattenFibre ρ (S.ce (P.fibreRep ρ) m) =
      S'.ceOn ρ (Finset.univ.erase P.copy) (P.flattenFibre ρ m) := by
  have hρ'' := P.isRationalRep_fibreRep ρ hρ
  refine cochains_induction (P := fun m => P.flattenFibre ρ (S.ce (P.fibreRep ρ) m) =
    S'.ceOn ρ (Finset.univ.erase P.copy) (P.flattenFibre ρ m)) hm ?_ (fun a b ha hb ea eb => ?_)
    fun α hα w => ?_
  · rw [ce, ceOn_zero hρ'']
    show P.flatten (0 : Finset (Root n ℓ) → S.Point → Finset (Root n 1) → P.fibre.Point → W) =
      S'.ceOn ρ _ (P.flatten 0)
    rw [flatten_zero, ceOn_zero hρ]
  · rw [ce] at ea eb ⊢
    rw [ceOn_add hρ'' ha hb, flattenFibre_add, flattenFibre_add, ea, eb,
      ceOn_add hρ (P.flatten_mem_cochains ρ ha) (P.flatten_mem_cochains ρ hb)]
  · rw [ce, ceOn_scalarMul hρ'' _ hα (const_mem_cochains w), flattenFibre_add,
      flattenFibre_scalarMul, flattenFibre_scalarMul, flattenFibre_scalarMul,
      ceOn_scalarMul hρ _ (P.toMorphism.comap_mem_cochains hα) (fibreConst_mem w),
      P.ceOn_erase_comap hα, P.ceOn_erase_fibreConst hρ]
    congr 2
    funext T z
    simp only [Forms.totalSign]
    by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy P.toMorphism.copies)
    · obtain ⟨U, rfl⟩ := h
      rw [Morphism.comap, Morphism.comap, Forms.comap_apply_map, Forms.comap_apply_map,
        Finset.card_map]
      rfl
    · push Not at h
      rw [Morphism.comap, Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h,
        Forms.comap_apply_of_forall_ne _ _ h]
      simp

variable {F : S.Point → ℂ}

/-- The differential of a factorization pushed along a projection: on a constant form on the
target, the Chevalley–Eilenberg differential of the forgotten copy plus the differential of the
factorization with all its corrections, read as a form on the target. -/
def pushDiff (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)) :
    S.Field (P.fibreModule X.rep) (P.fibreModule X.rep) := fun U x =>
  { toFun := fun w =>
      ⟨P.unflatten (S'.ceOn X.rep {P.copy} (P.fibreConst X.rep w) +
          S'.act X.sign X.sign X.diff (P.fibreConst X.rep w)) U x,
        (pushField (P.isFibreOperator_inner X.rational X.sign_sign X.sign_rep X.homogeneous)
          U x w).2⟩
    map_add' := fun v w => map_add
      (pushField (P.isFibreOperator_inner X.rational X.sign_sign X.sign_rep X.homogeneous) U x) v w
    map_smul' := fun c w => map_smul
      (pushField (P.isFibreOperator_inner X.rational X.sign_sign X.sign_rep X.homogeneous) U x)
      c w }

/-- That differential is the field of the operator `d_ce + D` on flattened forms. -/
theorem pushDiff_eq_pushField (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)) :
    P.pushDiff X =
      pushField (P.isFibreOperator_inner X.rational X.sign_sign X.sign_rep X.homogeneous) :=
  rfl

/-- The total operator of a pushed factorization is that of the factorization, on flattened
forms. -/
theorem flatten_total (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    {m : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep}
    (hm : m ∈ S.cochains (P.fibreModule X.rep)) :
    P.flattenFibre X.rep (S.totalOp (P.fibreRep X.rep) (P.fibreSign X.rep X.sign X.sign_rep)
        (P.pushDiff X) m) =
      X.total (P.flattenFibre X.rep m) := by
  rw [totalOp, flattenFibre_add, P.flatten_ce X.rational hm, pushDiff_eq_pushField,
    flatten_act_pushField X.sign_rep X.sign_rep X.sign_sign _ hm]
  show _ = S'.ce X.rep _ + S'.act X.sign X.sign X.diff _
  rw [P.ceOn_univ_split, add_assoc]

/-- The operators of the forgotten copy keep a constant free of the other generators. -/
theorem ceOn_copy_fibreConst_join (w : P.fibreModule ρ) {U : Finset (Root n ℓ)} (hU : U ≠ ∅)
    (V : Finset (Root n 1)) (z : S'.Point) :
    S'.ceOn ρ {P.copy} (P.fibreConst ρ w) (Root.join P.copy U V) z = 0 := by
  have hvanish : ∀ T : Finset (Root n (ℓ + 1)), (∃ a : Root n ℓ, Root.outer P.copy a ∈ T) →
      P.fibreConst ρ w T = 0 := by
    rintro T ⟨a, ha⟩
    obtain ⟨U', V', rfl⟩ : ∃ U' V', Root.join P.copy U' V' = T :=
      ⟨_, _, Root.join_parts P.copy T⟩
    funext z
    obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
    rw [fibreConst_join, if_neg]
    · rfl
    · intro h
      simp [Root.outer_mem_join, h] at ha
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hU
  have hmem : Root.outer P.copy a ∈ Root.join P.copy U V := (Root.outer_mem_join P.copy).2 ha
  have herase : ∀ (b : Root n (ℓ + 1)) (T : Finset (Root n (ℓ + 1))), b.copy = P.copy →
      Root.outer P.copy a ∈ T → Root.outer P.copy a ∈ T.erase b := fun b T hb h =>
    Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne P.copy a.copy ((congrArg Root.copy e).trans hb),
      h⟩
  simp only [ceOn, Finset.sum_apply, Pi.sub_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hb' : b.copy = P.copy := Finset.mem_singleton.1 (Finset.mem_filter.1 hb).2
  have h₁ : Forms.ext b (S'.lieForm ρ b (P.fibreConst ρ w)) (Root.join P.copy U V) z = 0 := by
    rw [Forms.ext_apply]
    split_ifs
    · rw [lieForm, hvanish _ ⟨a, herase b _ hb' hmem⟩, lie_zero]
      simp
    · rfl
  rw [h₁, bracketForm, Finset.sum_apply, Finset.sum_apply, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Forms.ext_apply]
  split_ifs
  · rw [Forms.ext_apply]
    split_ifs
    · simp only [Forms.int]
      split_ifs
      · simp
      · rw [hvanish _ ⟨a, Finset.mem_insert_of_mem (herase ⟨b.copy, j, b.col, j.2.2⟩ _ hb'
          (herase ⟨b.copy, b.row, j, j.2.1⟩ _ hb' hmem))⟩]
        simp
    · simp
  · rfl

/-- The derived quotient by a copy of the Borel subgroup, pushed forward along a projection: the
underlying representation is that of torus-invariant forms on the fibre.

See more: oblomkov-rozansky-knot-homology-sheaves p.47
Convention: the module is written through a given splitting of the source as the target times a fibre, with the forms of the other copies before those of the forgotten copy. -/
def pushObj (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)) :
    MixedFactorization S F where
  carrier := P.fibreModule X.rep
  rep := P.fibreRep X.rep
  rational := P.isRationalRep_fibreRep X.rep X.rational
  sign := P.fibreSign X.rep X.sign X.sign_rep
  sign_sign w := Subtype.ext (funext fun V => funext fun y => by
    simp [X.sign_sign, smul_smul, ← mul_pow])
  sign_rep h w := Subtype.ext (funext fun V => funext fun y => by
    show (-1 : ℂ) ^ V.card • X.sign (P.rawRep X.rep h w.1 V y) =
      P.rawRep X.rep h (P.fibreSign X.rep X.sign X.sign_rep w).1 V y
    simp [X.sign_rep, smul_comm ((-1 : ℂ) ^ V.card)])
  diff := P.pushDiff X
  homogeneous := isHomogeneous_pushField X.sign_rep X.sign_rep
    (P.isFibreOperator_inner X.rational X.sign_sign X.sign_rep X.homogeneous)
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hraise⟩ := X.filtered
    refine ⟨N, fun k =>
      { carrier := {w | ∀ V y, w.1 V y ∈ Φ k}
        add_mem' := fun ha hb V y => add_mem (ha V y) (hb V y)
        zero_mem' := fun V y => Submodule.zero_mem _
        smul_mem' := fun c w hw V y => Submodule.smul_mem _ c (hw V y) }, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine eq_top_iff.2 fun w _ V y => ?_
      rw [h0]
      exact Submodule.mem_top
    · refine eq_bot_iff.2 fun w hw => ?_
      refine Subtype.ext (funext fun V => funext fun y => ?_)
      have := hw V y
      rw [hN, Submodule.mem_bot] at this
      exact this
    · exact fun i j hij w hw V y => hanti hij (hw V y)
    · exact fun k h w hw V y => Submodule.smul_mem _ _ (hrep k _ _ (hw V _))
    · exact fun k w hw V y => Submodule.smul_mem _ _ (hsign k _ (hw V y))
    · intro U hU x k w hw V y
      show P.unflatten _ U x V y ∈ Φ (k + 1)
      refine Submodule.smul_mem _ _ ?_
      rw [Pi.add_apply, Pi.add_apply, P.ceOn_copy_fibreConst_join w hU, zero_add, act,
        Forms.mul]
      refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
      simp only [LinearMap.id_coe, id_eq]
      obtain ⟨U', V', h'⟩ : ∃ U' V', Root.join P.copy U' V' = Root.join P.copy U V \ T :=
        ⟨_, _, Root.join_parts P.copy _⟩
      rw [← h', fibreConst_join]
      split_ifs with hU'
      · have hTne : T ≠ ∅ := by
          rintro rfl
          rw [Finset.sdiff_empty] at h'
          have := congrArg (Root.outerPart P.copy) h'
          simp only [Root.outerPart_join] at this
          exact hU (this ▸ hU')
        rw [conjParity_pow_of_parity X.sign_sign X.homogeneous.parity, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (hraise T hTne _ k _ (hw _ _))
      · rw [map_zero]
        exact Submodule.zero_mem _
  total_total m hm := by
    refine P.flattenFibre_injective X.rep ?_
    have hmem : S.totalOp (P.fibreRep X.rep) (P.fibreSign X.rep X.sign X.sign_rep)
        (P.pushDiff X) m ∈ S.cochains (P.fibreModule X.rep) :=
      add_mem (ceOn_mem_cochains (P.isRationalRep_fibreRep X.rep X.rational) hm)
        (act_mem_cochains (isHomogeneous_pushField X.sign_rep X.sign_rep
          (P.isFibreOperator_inner X.rational X.sign_sign X.sign_rep X.homogeneous)).regular hm)
    rw [P.flatten_total X hmem, P.flatten_total X hm]
    refine (X.total_total _ (P.flatten_mem_cochains X.rep hm)).trans ?_
    funext T z
    simp only [potentialMul, flatten, Submodule.coe_smul, Pi.smul_apply]
    exact smul_comm _ _ _

/-- The field of a map pushed along a projection: on a constant form on the target, the action of
the map, read as a form on the target. -/
def pushMapField {X Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}
    (f : X ⟶ Y) : S.Field (P.fibreModule X.rep) (P.fibreModule Y.rep) := fun U x =>
  { toFun := fun w =>
      ⟨P.unflatten (S'.act X.sign Y.sign f.field (P.fibreConst X.rep w)) U x,
        (pushField (P.isFibreOperator_act X.sign_sign f.homogeneous) U x w).2⟩
    map_add' := map_add (pushField (P.isFibreOperator_act X.sign_sign f.homogeneous) U x)
    map_smul' := map_smul (pushField (P.isFibreOperator_act X.sign_sign f.homogeneous) U x) }

/-- The push-forward of a map. -/
def pushMap {X Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)} (f : X ⟶ Y) :
    P.pushObj X ⟶ P.pushObj Y :=
  ⟨P.pushMapField f, isHomogeneous_pushField X.sign_rep Y.sign_rep
      (P.isFibreOperator_act X.sign_sign f.homogeneous), fun m hm => by
    have hQ := P.isFibreOperator_act X.sign_sign f.homogeneous
    refine P.flattenFibre_injective Y.rep ?_
    show P.flattenFibre Y.rep (S.act (P.fibreSign X.rep X.sign X.sign_rep)
        (P.fibreSign Y.rep Y.sign Y.sign_rep) (pushField hQ)
        (S.totalOp (P.fibreRep X.rep) (P.fibreSign X.rep X.sign X.sign_rep) (P.pushDiff X) m)) =
      P.flattenFibre Y.rep (S.totalOp (P.fibreRep Y.rep) (P.fibreSign Y.rep Y.sign Y.sign_rep)
        (P.pushDiff Y) (S.act (P.fibreSign X.rep X.sign X.sign_rep)
          (P.fibreSign Y.rep Y.sign Y.sign_rep) (pushField hQ) m))
    have h₁ : S.totalOp (P.fibreRep X.rep) (P.fibreSign X.rep X.sign X.sign_rep) (P.pushDiff X) m ∈
        S.cochains (P.fibreModule X.rep) := (P.pushObj X).total_mem_cochains hm
    rw [flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign hQ h₁, P.flatten_total X hm,
      f.comm _ (P.flatten_mem_cochains X.rep hm),
      P.flatten_total Y (act_mem_cochains (isHomogeneous_pushField X.sign_rep Y.sign_rep hQ).regular
        hm),
      flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign hQ hm]⟩

/-- The identity pushes forward to the identity. -/
theorem pushMap_id (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)) :
    P.pushMap (𝟙 X) = 𝟙 (P.pushObj X) :=
  EquivariantFactorization.Hom.ext <| by
    refine field_ext_of_const (σ := P.fibreSign X.rep X.sign X.sign_rep)
      (σ' := P.fibreSign X.rep X.sign X.sign_rep) fun w => P.flattenFibre_injective X.rep ?_
    show P.flattenFibre X.rep (S.act (P.fibreSign X.rep X.sign X.sign_rep)
        (P.fibreSign X.rep X.sign X.sign_rep)
        (pushField (P.isFibreOperator_act X.sign_sign (EquivariantFactorization.Hom.homogeneous
          (𝟙 X)))) (Forms.single ∅ fun _ => w)) =
      P.flattenFibre X.rep (S.act (P.fibreSign X.rep X.sign X.sign_rep)
        (P.fibreSign X.rep X.sign X.sign_rep) (S.idField (P.fibreModule X.rep))
        (Forms.single ∅ fun _ => w))
    rw [flatten_act_pushField X.sign_rep X.sign_rep X.sign_sign _ (const_mem_cochains w),
      act_idField (σ := P.fibreSign X.rep X.sign X.sign_rep) (P.pushObj X).sign_sign,
      EquivariantFactorization.id_field, act_idField X.sign_sign]

/-- A composite pushes forward to the composite. -/
theorem pushMap_comp {X Y Z : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}
    (f : X ⟶ Y) (g : Y ⟶ Z) : P.pushMap (f ≫ g) = P.pushMap f ≫ P.pushMap g :=
  EquivariantFactorization.Hom.ext <| by
    have hf := P.isFibreOperator_act X.sign_sign f.homogeneous
    have hg := P.isFibreOperator_act Y.sign_sign g.homogeneous
    refine field_ext_of_const (σ := P.fibreSign X.rep X.sign X.sign_rep)
      (σ' := P.fibreSign Z.rep Z.sign Z.sign_rep) fun w => P.flattenFibre_injective Z.rep ?_
    show P.flattenFibre Z.rep (S.act (P.fibreSign X.rep X.sign X.sign_rep)
        (P.fibreSign Z.rep Z.sign Z.sign_rep)
        (pushField (P.isFibreOperator_act X.sign_sign (f ≫ g).homogeneous))
        (Forms.single ∅ fun _ => w)) =
      P.flattenFibre Z.rep (S.act (P.fibreSign X.rep X.sign X.sign_rep)
        (P.fibreSign Z.rep Z.sign Z.sign_rep)
        (S.compField (P.fibreSign Y.rep Y.sign Y.sign_rep) (P.fibreSign Z.rep Z.sign Z.sign_rep)
          (pushField hg) (pushField hf)) (Forms.single ∅ fun _ => w))
    rw [flatten_act_pushField X.sign_rep Z.sign_rep X.sign_sign _ (const_mem_cochains w),
      act_compField (σ' := P.fibreSign Y.rep Y.sign Y.sign_rep) (P.pushObj Y).sign_sign,
      flatten_act_pushField Y.sign_rep Z.sign_rep Y.sign_sign hg
        (act_mem_cochains (isHomogeneous_pushField X.sign_rep Y.sign_rep hf).regular
          (const_mem_cochains w)),
      flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign hf (const_mem_cochains w),
      EquivariantFactorization.comp_field, act_compField Y.sign_sign]

/-- The derived quotient and push-forward along a projection, as a functor.

See more: oblomkov-rozansky-knot-homology-sheaves p.47, the derived quotient by one copy of `B` -/
def push : MixedFactorization S' (fun z => F (P.toMorphism.toFun z)) ⥤
    MixedFactorization S F where
  obj := P.pushObj
  map f := P.pushMap f
  map_id X :=
    EquivariantFactorization.Hom.ext (congrArg EquivariantFactorization.Hom.field (P.pushMap_id X))
  map_comp f g := EquivariantFactorization.Hom.ext
    (congrArg EquivariantFactorization.Hom.field (P.pushMap_comp f g))

/-- The push-forwards of homotopic maps are homotopic. -/
theorem homotopic_push {X Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}
    {f g : X ⟶ Y} (h : EquivariantFactorization.homotopic f g) :
    EquivariantFactorization.homotopic (P.pushMap f) (P.pushMap g) := by
  obtain ⟨k, hk, e⟩ := h
  have hf := P.isFibreOperator_act X.sign_sign f.homogeneous
  have hg := P.isFibreOperator_act X.sign_sign g.homogeneous
  have hK := P.isFibreOperator_act X.sign_sign hk
  have hKh := isHomogeneous_pushField X.sign_rep Y.sign_rep hK
  refine ⟨pushField hK, hKh, fun (m : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep)
    (hm : m ∈ S.cochains (P.fibreModule X.rep)) => P.flattenFibre_injective Y.rep ?_⟩
  show P.flattenFibre Y.rep (S.act (P.fibreSign X.rep X.sign X.sign_rep)
      (P.fibreSign Y.rep Y.sign Y.sign_rep) (pushField hf - pushField hg) m) =
    P.flattenFibre Y.rep (S.totalOp (P.fibreRep Y.rep) (P.fibreSign Y.rep Y.sign Y.sign_rep)
        (P.pushDiff Y) (S.act (P.fibreSign X.rep X.sign X.sign_rep)
          (P.fibreSign Y.rep Y.sign Y.sign_rep) (pushField hK) m) +
      S.act (P.fibreSign X.rep X.sign X.sign_rep) (P.fibreSign Y.rep Y.sign Y.sign_rep)
        (pushField hK)
        (S.totalOp (P.fibreRep X.rep) (P.fibreSign X.rep X.sign X.sign_rep) (P.pushDiff X) m))
  have hm' : S.totalOp (P.fibreRep X.rep) (P.fibreSign X.rep X.sign X.sign_rep) (P.pushDiff X) m ∈
      S.cochains (P.fibreModule X.rep) := (P.pushObj X).total_mem_cochains hm
  have hsub : ∀ x y, P.flattenFibre Y.rep (x - y) =
      P.flattenFibre Y.rep x - P.flattenFibre Y.rep y :=
    map_sub (AddMonoidHom.mk' (P.flattenFibre Y.rep) (P.flattenFibre_add Y.rep))
  rw [sub_act, hsub, flattenFibre_add,
    flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign hK hm', P.flatten_total X hm,
    P.flatten_total Y (act_mem_cochains hKh.regular hm),
    flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign hK hm,
    flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign hf hm,
    flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign hg hm, ← sub_act,
    e _ (P.flatten_mem_cochains X.rep hm)]

/-- The derived quotient and push-forward along a projection, on the homotopy categories.

See more: oblomkov-rozansky-knot-homology-sheaves p.47, the derived quotient by one copy of `B` -/
def pushHomotopy : LargeHomotopyCategory S' (fun z => F (P.toMorphism.toFun z)) (split := false) ⥤
    LargeHomotopyCategory S F (split := false) :=
  CategoryTheory.Quotient.lift _ (P.push ⋙ CategoryTheory.Quotient.functor _)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (P.homotopic_push h)

end BorelSpace.Projection

end MatrixFactorization
