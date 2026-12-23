import Canon.Lemmas.HomotopyGroup.CollapseOrder
import Canon.Lemmas.StableHomotopy.FibreSphere

/-!
# The class of the fibre sphere is not trivial

For the Thom spectrum of the trivial bundles `ℝ^{q+n}` over the orbit spaces of
`P × V_m(ℝ^{q+n})`, the map `[p, A, v] ↦ ((1 - |v|²) v, |v|²)` forgets the point of the base: it
takes the Thom space over `X_q` onto the disc `D^{q+n}` with its boundary collapsed, a sphere. A
loop `I^N → Thom(X_q)`, `N = q + n`, that takes the cube to the disc over one point of the base by
the iterated structure maps, with the coordinates in some order, is a fibre sphere. The suspension
of a fibre sphere is a fibre sphere, and the forgetful map takes a fibre sphere onto the sphere,
injectively away from the boundary of the cube: its image is a generator of the homotopy group of
the sphere, which is infinite cyclic. Hence the class of the fibre sphere in `π_n` of the
spectrum, a model of `Σⁿ (P/Γ)₊`, has infinite order and is not a square: the collapse of the
base to a point takes it to the fundamental class of the sphere `Sⁿ`.

## Main results

* `StiefelThom.IsFibreSphere.not_homotopic_const`: a fibre sphere is not homotopic to the constant
  loop.
* `StiefelThom.injective_zpow_fibreClass`, `StiefelThom.fibreClass_ne_one`: the class of the fibre
  sphere has infinite order, and is not trivial.
* `StiefelThom.not_exists_mul_self_eq_fibreClass`: the class of the fibre sphere is not a square.
-/

open Matrix CategoryTheory
open scoped unitInterval

namespace StiefelThom

variable {Γ : Type} [Group Γ] {P : Type} [MulAction Γ P] {c : Bool} {q n m N : ℕ}

/-- The coordinates of `ℝ^{(q+1)+n}` are those of `ℝ^{q+n}` and the new coordinate. -/
def snocEquiv (q n : ℕ) : (Fin q ⊕ Fin n) ⊕ Unit ≃ Fin (q + 1) ⊕ Fin n where
  toFun := Sum.elim (Sum.map Fin.castSucc id) fun _ => Sum.inl (Fin.last q)
  invFun := Sum.elim (Fin.lastCases (Sum.inr ()) fun i => Sum.inl (Sum.inl i))
    fun j => Sum.inl (Sum.inr j)
  left_inv := by rintro ((i | j) | u) <;> simp
  right_inv := by
    rintro (i | j)
    · induction i using Fin.lastCases <;> simp
    · rfl

/-- A family with a value at the new coordinate, read along `snocEquiv`. -/
theorem snoc_snocEquiv {α : Type*} (f : Fin q ⊕ Fin n → α) (z : α)
    (x : (Fin q ⊕ Fin n) ⊕ Unit) : snoc f z (snocEquiv q n x) = Sum.elim f (fun _ => z) x := by
  rcases x with x | u
  · exact snoc_map f z x
  · exact snoc_inl_last f z

section Fold

variable (ρ : Γ →* orthogonalGroup (Fin m) ℝ)

/-- The map `[p, A, v] ↦ ((1 - |v|²) v, |v|²)` of the Thom space to `ℝ^{q+n} × ℝ`, which forgets
the point of the base and takes the base point to `(0, 1)`. -/
noncomputable def Space.fold : Space ρ P c n q → (Fin q ⊕ Fin n → ℝ) × ℝ :=
  Quotient.lift (Sum.elim (fun x : Disc P c q n m =>
      ((1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2, x.1.2.2 ⬝ᵥ x.1.2.2)) fun _ => (0, 1)) (by
    have hcoll : ∀ a : Disc P c q n m ⊕ Unit, IsCollapsed a →
        Sum.elim (fun x : Disc P c q n m =>
          ((1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2, x.1.2.2 ⬝ᵥ x.1.2.2)) (fun _ => (0, 1)) a =
            (0, 1) := by
      rintro (x | u) ha
      · have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := ha
        simp only [Sum.elim_inl, hx, sub_self, zero_smul]
      · rfl
    rintro a b (⟨ha, hb⟩ | ⟨γ, rfl⟩)
    · rw [hcoll a ha, hcoll b hb]
    · rcases a with x | u <;> rfl)

/-- The value of `Space.fold` at the class of a point of the disc bundle. -/
theorem Space.fold_mk (x : Disc P c q n m) :
    Space.fold ρ (Space.mk ρ x) = ((1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2, x.1.2.2 ⬝ᵥ x.1.2.2) :=
  rfl

/-- The map `Space.fold` is continuous. -/
theorem Space.continuous_fold [TopologicalSpace P] :
    Continuous (Space.fold ρ : Space ρ P c n q → (Fin q ⊕ Fin n → ℝ) × ℝ) := by
  have hvec : Continuous fun x : Disc P c q n m => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hdot : Continuous fun x : Disc P c q n m => x.1.2.2 ⬝ᵥ x.1.2.2 :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hvec).mul ((continuous_apply i).comp hvec)
  exact (Continuous.sumElim (((continuous_const.sub hdot).smul hvec).prodMk hdot)
    continuous_const).quotient_lift _

end Fold

section Loops

variable {ρ : Γ →* orthogonalGroup (Fin m) ℝ} [TopologicalSpace P]

/-- A loop `I^N → Thom(X_q)` is a fibre sphere when it takes each point `u` of the cube to a point
of the Thom space whose vector is the vector of the unit ball of `ℝ^N` that the iterated structure
maps assign to `u`, with its coordinates read in some order as those of `ℝ^{q+n}`. -/
def IsFibreSphere
    (γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)) : Prop :=
  ∃ e : Fin q ⊕ Fin n ≃ Fin N ⊕ Fin 0, ∀ u, ∃ x : Disc P c q n m,
    γ u = Space.mk ρ x ∧ x.1.2.2 = fun r => (Disc.ofCube () false N u).1.2.2 (e r)

/-- The suspension of a fibre sphere is a fibre sphere. -/
theorem IsFibreSphere.suspendLoop
    {γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)}
    (h : IsFibreSphere γ) : IsFibreSphere ((spectrum ρ P c n).suspendLoop q N γ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(snocEquiv q n).symm.trans ((e.sumCongr (Equiv.refl Unit)).trans (snocEquiv N 0)),
    fun u => ?_⟩
  obtain ⟨x, hx, hv⟩ := he fun i => u i.succ
  refine ⟨Disc.raise (u 0) x, ?_, ?_⟩
  · rw [SequentialSpectrum.suspendLoop_apply, hx]
    rfl
  · rw [Disc.raise_vector, hv, Disc.ofCube_succ, Disc.raise_vector]
    funext r
    obtain ⟨y, rfl⟩ := (snocEquiv q n).surjective r
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, snoc_snocEquiv,
      snoc_snocEquiv]
    rcases y with y | y <;> rfl

/-- The map `Space.fold` of the Thom space onto its image, the disc `D^{q+n}` with its boundary
collapsed. -/
noncomputable def Space.foldRange :
    C(Space ρ P c n q, Set.range (Space.fold ρ : Space ρ P c n q → _)) :=
  ⟨Set.rangeFactorization (Space.fold ρ), (Space.continuous_fold ρ).subtype_mk _⟩

/-- The image of a loop of the Thom space in the disc with its boundary collapsed. -/
noncomputable def foldLoop
    (γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)) :
    GenLoop (Fin N) (Set.range (Space.fold ρ : Space ρ P c n q → _))
      (Space.foldRange (Space.base ρ)) :=
  ⟨Space.foldRange.comp γ.1, fun u hu => congrArg Space.foldRange (γ.2 u hu)⟩

/-- The image of a loop at a point of the cube. -/
@[simp]
theorem foldLoop_apply
    (γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q))
    (u : Fin N → I) : foldLoop γ u = Space.foldRange (γ u) :=
  rfl

/-- The image of the concatenation of two loops is the concatenation of their images. -/
theorem foldLoop_transAt (i : Fin N)
    (γ γ' : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)) :
    foldLoop (GenLoop.transAt i γ γ') = GenLoop.transAt i (foldLoop γ) (foldLoop γ') := by
  refine GenLoop.ext _ _ fun y => ?_
  simp only [foldLoop_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The homomorphism `π_N (Thom(X_q)) → π_N (D^{q+n} / ∂D^{q+n})` of the map that forgets the
point of the base. -/
noncomputable def foldHom [Nonempty (Fin N)] :
    HomotopyGroup (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q) →*
      HomotopyGroup (Fin N) (Set.range (Space.fold ρ : Space ρ P c n q → _))
        (Space.foldRange (Space.base ρ)) where
  toFun := Quotient.map foldLoop fun _ _ h =>
    ContinuousMap.HomotopicRel.comp_continuousMap h Space.foldRange
  map_one' := rfl
  map_mul' := by
    rintro ⟨γ⟩ ⟨γ'⟩
    have i : Fin N := Classical.arbitrary _
    exact ((congrArg (Quotient.map foldLoop fun _ _ h =>
      ContinuousMap.HomotopicRel.comp_continuousMap h Space.foldRange)
        (HomotopyGroup.mul_spec (i := i))).trans
          (congrArg Quotient.mk' (foldLoop_transAt i γ' γ))).trans
            (HomotopyGroup.mul_spec (i := i)).symm

/-- The image of a fibre sphere at a point of the cube. -/
theorem foldLoop_apply_of_eq_mk
    (γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q))
    (u : Fin N → I) (x : Disc P c q n m) (hx : γ u = Space.mk ρ x) :
    (foldLoop γ u).1 = ((1 - x.1.2.2 ⬝ᵥ x.1.2.2) • x.1.2.2, x.1.2.2 ⬝ᵥ x.1.2.2) :=
  (congrArg (Space.fold ρ) hx).trans (Space.fold_mk ρ x)

/-- The image of a fibre sphere of positive dimension is onto the disc with its boundary
collapsed. -/
theorem IsFibreSphere.surjective_foldLoop (hN : 0 < N)
    {γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)}
    (h : IsFibreSphere γ) : Function.Surjective (foldLoop γ) := by
  obtain ⟨e, he⟩ := h
  rintro ⟨_, z, rfl⟩
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
  · have hw : (fun j => x.1.2.2 (e.symm j)) ⬝ᵥ (fun j => x.1.2.2 (e.symm j)) ≤ 1 :=
      (comp_equiv_dotProduct_comp_equiv x.1.2.2 x.1.2.2 e.symm).trans_le x.2.2.2
    obtain ⟨u, hu⟩ := Disc.exists_ofCube_vector_eq () false N _ hw
    obtain ⟨y, hy, hyv⟩ := he u
    have hyx : y.1.2.2 = x.1.2.2 :=
      hyv.trans (funext fun r => (congrFun hu (e r)).trans
        (congrArg x.1.2.2 (e.symm_apply_apply r)))
    refine ⟨u, Subtype.ext ((foldLoop_apply_of_eq_mk γ u y hy).trans ?_)⟩
    rw [hyx]
    rfl
  · exact ⟨fun _ => 0, Subtype.ext (congrArg (Space.fold ρ)
      (γ.2 (fun _ => 0) ⟨⟨0, hN⟩, Or.inl rfl⟩))⟩

/-- The image of a fibre sphere identifies two points of the cube only when both lie on its
boundary. -/
theorem IsFibreSphere.eq_of_foldLoop_eq
    {γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)}
    (h : IsFibreSphere γ) (u u' : Fin N → I) (huu : foldLoop γ u = foldLoop γ u') :
    (u ∈ Cube.boundary (Fin N) ∧ u' ∈ Cube.boundary (Fin N)) ∨ u = u' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, hy, hyv⟩ := he u
  obtain ⟨y', hy', hyv'⟩ := he u'
  have key : ((1 - y.1.2.2 ⬝ᵥ y.1.2.2) • y.1.2.2, y.1.2.2 ⬝ᵥ y.1.2.2) =
      ((1 - y'.1.2.2 ⬝ᵥ y'.1.2.2) • y'.1.2.2, y'.1.2.2 ⬝ᵥ y'.1.2.2) :=
    ((foldLoop_apply_of_eq_mk γ u y hy).symm.trans (congrArg Subtype.val huu)).trans
      (foldLoop_apply_of_eq_mk γ u' y' hy')
  have h2 : y.1.2.2 ⬝ᵥ y.1.2.2 = y'.1.2.2 ⬝ᵥ y'.1.2.2 := congrArg Prod.snd key
  have hd : y.1.2.2 ⬝ᵥ y.1.2.2 = (Disc.ofCube () false N u).1.2.2 ⬝ᵥ
      (Disc.ofCube () false N u).1.2.2 := by
    rw [hyv]
    exact comp_equiv_dotProduct_comp_equiv _ _ e
  have hd' : y'.1.2.2 ⬝ᵥ y'.1.2.2 = (Disc.ofCube () false N u').1.2.2 ⬝ᵥ
      (Disc.ofCube () false N u').1.2.2 := by
    rw [hyv']
    exact comp_equiv_dotProduct_comp_equiv _ _ e
  by_cases h1 : y.1.2.2 ⬝ᵥ y.1.2.2 = 1
  · exact Or.inl ⟨(Disc.ofCube_dotProduct_eq_one_iff () false N u).1 (hd ▸ h1),
      (Disc.ofCube_dotProduct_eq_one_iff () false N u').1 (hd' ▸ h2 ▸ h1)⟩
  · have hne : 1 - y.1.2.2 ⬝ᵥ y.1.2.2 ≠ 0 := fun h0 => h1 (sub_eq_zero.1 h0).symm
    have hvv : y.1.2.2 = y'.1.2.2 := by
      have h3 : (1 - y.1.2.2 ⬝ᵥ y.1.2.2) • y.1.2.2 = (1 - y.1.2.2 ⬝ᵥ y.1.2.2) • y'.1.2.2 :=
        (congrArg Prod.fst key).trans
          (congrArg (fun r : ℝ => (1 - r) • y'.1.2.2) h2.symm)
      exact smul_right_injective _ hne h3
    refine Disc.eq_of_ofCube_vector_eq () () false N u u' (funext fun j => ?_)
    have h4 := congrFun (hyv.symm.trans (hvv.trans hyv')) (e.symm j)
    rwa [Equiv.apply_symm_apply] at h4

/-- A fibre sphere of positive dimension is not homotopic to the constant loop: the map
`Space.fold` takes it onto the image of the Thom space, a Hausdorff space, injectively away from
the boundary of the cube. -/
theorem IsFibreSphere.not_homotopic_const (hN : 0 < N)
    {γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)}
    (h : IsFibreSphere γ) : ¬ GenLoop.Homotopic γ GenLoop.const := fun hγ =>
  GenLoop.not_homotopic_const_of_collapse hN (foldLoop γ) (h.surjective_foldLoop hN)
    h.eq_of_foldLoop_eq (ContinuousMap.HomotopicRel.comp_continuousMap hγ Space.foldRange)

/-- The powers of the class of a fibre sphere are pairwise different. -/
theorem IsFibreSphere.injective_zpow [Nonempty (Fin N)]
    {γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)}
    (h : IsFibreSphere γ) :
    Function.Injective fun j : ℤ => GenLoop.homotopyClass γ ^ j := by
  intro j j' hjj
  have hN : 0 < N := Fin.pos_iff_nonempty.2 inferInstance
  refine GenLoop.injective_zpow_homotopyClass_of_collapse (foldLoop γ)
    (h.surjective_foldLoop hN) h.eq_of_foldLoop_eq ?_
  have key := congrArg foldHom hjj
  rwa [map_zpow, map_zpow] at key

/-- The class of a fibre sphere is not a square: the image of the Thom space is a sphere, whose
homotopy group is infinite cyclic on the class of the image of the fibre sphere. -/
theorem IsFibreSphere.not_exists_mul_self [Nonempty (Fin N)]
    {γ : GenLoop (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q)}
    (h : IsFibreSphere γ) :
    ¬ ∃ b : HomotopyGroup (Fin N) ((spectrum ρ P c n).space q) ((spectrum ρ P c n).base q),
      b * b = GenLoop.homotopyClass γ := by
  rintro ⟨b, hb⟩
  have hN : 0 < N := Fin.pos_iff_nonempty.2 inferInstance
  obtain ⟨a, ha⟩ : ∃ a : ℤ, GenLoop.homotopyClass (foldLoop γ) ^ a = foldHom b := by
    induction b using Quotient.inductionOn with
    | _ β =>
      exact Subgroup.mem_zpowers_iff.1 (GenLoop.homotopyClass_mem_zpowers_of_collapse (foldLoop γ)
        (h.surjective_foldLoop hN) h.eq_of_foldLoop_eq (foldLoop β))
  have key : GenLoop.homotopyClass (foldLoop γ) ^ (a + a) =
      GenLoop.homotopyClass (foldLoop γ) ^ (1 : ℤ) := by
    rw [_root_.zpow_add, ha, ← map_mul, hb, zpow_one]
    rfl
  have := GenLoop.injective_zpow_homotopyClass_of_collapse (foldLoop γ)
    (h.surjective_foldLoop hN) h.eq_of_foldLoop_eq key
  omega

/-- The bonding maps of the colimit that defines the homotopy groups of the spectrum take the
class of a fibre sphere to classes of fibre spheres. -/
theorem IsFibreSphere.exists_bonding (a b : ℕ)
    {γ : GenLoop (Fin (a + 2 + 0)) ((spectrum ρ P c n).space (b + 0))
      ((spectrum ρ P c n).base (b + 0))}
    (h : IsFibreSphere γ) (l : ℕ) :
    ∃ δ : GenLoop (Fin (a + 2 + l)) ((spectrum ρ P c n).space (b + l))
        ((spectrum ρ P c n).base (b + l)),
      IsFibreSphere δ ∧ (spectrum ρ P c n).bonding a b 0 l (Nat.zero_le l)
        (GenLoop.homotopyClass γ) = GenLoop.homotopyClass δ := by
  induction l with
  | zero => exact ⟨γ, h, (spectrum ρ P c n).bonding_self a b 0 _⟩
  | succ l ih =>
    obtain ⟨δ, hδ, e⟩ := ih
    exact ⟨(spectrum ρ P c n).suspendLoop (b + l) (a + 2 + l) δ, hδ.suspendLoop,
      ((spectrum ρ P c n).bonding_succ a b (Nat.zero_le l) _).trans
        (congrArg ((spectrum ρ P c n).suspensionHom (b + l) (a + 2 + l)) e)⟩

end Loops

section FibreClass

variable [TopologicalSpace P]

/-- The fibre sphere over a point of the base is a fibre sphere in the sense of
`IsFibreSphere`. -/
theorem isFibreSphere_fibreLoop (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ) (p : P)
    (B : Matrix (Fin q ⊕ Fin m) (Fin (m + 1)) ℝ) (hB : Bᵀ * B = 1) (h : q + m = N) :
    IsFibreSphere (fibreLoop ρ p B hB h) :=
  ⟨(finSumFinEquiv.trans (finCongr h)).trans (Equiv.sumEmpty (Fin N) (Fin 0)).symm,
    fun _ => ⟨_, rfl, rfl⟩⟩

/-- The class of the fibre sphere is the class in `π_m` of a fibre sphere of the first space that
enters the colimit. -/
theorem fibreClass_eq (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ) (p : P) :
    ∃ γ : GenLoop (Fin ((m : ℤ).toNat + 2 + 0))
        ((spectrum ρ P false m).space ((-(m : ℤ)).toNat + 2 + 0))
        ((spectrum ρ P false m).base ((-(m : ℤ)).toNat + 2 + 0)),
      IsFibreSphere γ ∧
        fibreClass ρ p = (spectrum ρ P false m).homotopyGroupOf m 0 (GenLoop.homotopyClass γ) :=
  ⟨_, isFibreSphere_fibreLoop ρ p (standardFrame ⟨0, by omega⟩)
    (transpose_standardFrame_mul_standardFrame _) (by omega), rfl⟩

/-- The class of the fibre sphere in `π_m` of the Thom spectrum of the trivial bundles `ℝ^{q+m}`
over the orbit spaces of `P × V_{m+1}(ℝ^{q+m})`, a model of `Σᵐ (P/Γ)₊`, has infinite order: its
powers are pairwise different. The collapse of the base to a point takes it to the fundamental
class of the sphere `Sᵐ`. -/
theorem injective_zpow_fibreClass (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ) (p : P) :
    Function.Injective fun j : ℤ => fibreClass ρ p ^ j := by
  obtain ⟨γ, hγ, e⟩ := fibreClass_eq ρ p
  intro j j' hjj
  have hjj' : fibreClass ρ p ^ j = fibreClass ρ p ^ j' := hjj
  rw [e, ← map_zpow, ← map_zpow, SequentialSpectrum.homotopyGroupOf_eq_iff] at hjj'
  obtain ⟨l, hl, hl', e'⟩ := hjj'
  obtain ⟨δ, hδ, e''⟩ := hγ.exists_bonding _ _ l
  rw [map_zpow, map_zpow] at e'
  exact hδ.injective_zpow ((congrArg (· ^ j) e''.symm).trans (e'.trans (congrArg (· ^ j') e'')))

/-- The class of the fibre sphere is not trivial. -/
theorem fibreClass_ne_one (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ) (p : P) :
    fibreClass ρ p ≠ 1 := fun h =>
  absurd (injective_zpow_fibreClass ρ p ((zpow_one _).trans (h.trans (zpow_zero _).symm)))
    one_ne_zero

/-- The class of the fibre sphere is not a square: it is not divisible by two in `π_m` of the
spectrum, since the collapse of the base to a point takes it to a generator of the infinite
cyclic group `π_m (Sᵐ)`. -/
theorem not_exists_mul_self_eq_fibreClass (ρ : Γ →* orthogonalGroup (Fin (m + 1)) ℝ) (p : P) :
    ¬ ∃ b : (spectrum ρ P false m).homotopyGroup m, b * b = fibreClass ρ p := by
  obtain ⟨γ, hγ, e⟩ := fibreClass_eq ρ p
  rintro ⟨b, hb⟩
  obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf (m : ℤ) b
  rw [e, ← map_mul, SequentialSpectrum.homotopyGroupOf_eq_iff] at hb
  obtain ⟨l, hj, hl, e'⟩ := hb
  obtain ⟨δ, hδ, e''⟩ := hγ.exists_bonding _ _ l
  rw [map_mul] at e'
  exact hδ.not_exists_mul_self ⟨_, e'.trans e''⟩

end FibreClass

end StiefelThom
