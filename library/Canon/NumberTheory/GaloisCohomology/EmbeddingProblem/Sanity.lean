import Canon.NumberTheory.GaloisCohomology.EmbeddingProblem

namespace EmbeddingProblem.Sanity

/-- `ℤ/2` written multiplicatively, with the discrete topology. -/
def C2 : Type := Multiplicative (ZMod 2)

instance : CommGroup C2 := inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))
instance : Fintype C2 := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))
instance : DecidableEq C2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
instance : TopologicalSpace C2 := ⊥
instance : DiscreteTopology C2 := ⟨rfl⟩

/-- The generator of `C2`. -/
def C2.gen : C2 := Multiplicative.ofAdd (1 : ZMod 2)

theorem C2.gen_ne_one : C2.gen ≠ 1 := by decide

/-- `ℤ/2` written multiplicatively, with the indiscrete topology. -/
def C2i : Type := Multiplicative (ZMod 2)

instance : CommGroup C2i := inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))
instance : TopologicalSpace C2i := ⊤
instance : IsTopologicalGroup C2i :=
  { continuous_mul := continuous_top, continuous_inv := continuous_top }

/-- The extension `1 → C2 → C2 → 1 → 1`. -/
def trivialExtension : GroupExtension C2 C2 Unit where
  inl := MonoidHom.id C2
  rightHom := 1
  inl_injective := Function.injective_id
  range_inl_eq_ker_rightHom := by ext x; simp
  rightHom_surjective := fun _ => ⟨1, rfl⟩

/-- The embedding problem for `1 → C2 → C2 → 1 → 1` over `Γ` (realise `ℤ/2` as a quotient). -/
def overTrivial (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] :
    EmbeddingProblem Γ C2 C2 Unit where
  extension := trivialExtension
  inl_mem_center _ := Subgroup.mem_center_iff.mpr fun y => mul_comm y _
  proj := 1
  isOpen_ker_proj := by simp
  proj_surjective := fun _ => ⟨1, rfl⟩

/-- The split extension `1 → C2 → C2 × C2 → C2 → 1`, `m ↦ (m, 1)` and `snd`. -/
def prodExtension : GroupExtension C2 (C2 × C2) C2 where
  inl := MonoidHom.inl C2 C2
  rightHom := MonoidHom.snd C2 C2
  inl_injective := fun _ _ h => congrArg Prod.fst h
  range_inl_eq_ker_rightHom := by
    ext ⟨a, b⟩
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    exact ⟨fun ⟨_, hy⟩ => (congrArg Prod.snd hy).symm, fun hb => ⟨a, Prod.ext rfl hb.symm⟩⟩
  rightHom_surjective := fun g => ⟨(1, g), rfl⟩

/-- The embedding problem for `prodExtension` over `Γ = C2 × C2` with `φ = fst`. -/
def prodProblem : EmbeddingProblem (C2 × C2) C2 (C2 × C2) C2 where
  extension := prodExtension
  inl_mem_center _ := Subgroup.mem_center_iff.mpr fun y => mul_comm y _
  proj := MonoidHom.fst C2 C2
  isOpen_ker_proj := isOpen_discrete _
  proj_surjective := fun g => ⟨(g, 1), rfl⟩

/-- In every embedding problem `E` acts trivially on `M` by conjugation (`M` is central, so a
trivial `G`-module).
Catalogue: nt-def-embedding-problem. -/
theorem conjAct_eq_one {Γ M E G : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CommGroup M] [Group E] [Finite E] [Group G] (P : EmbeddingProblem Γ M E G) (e : E) :
    P.extension.conjAct e = 1 := by
  ext m
  apply P.extension.inl_injective
  rw [GroupExtension.inl_conjAct_comm, MulAut.one_apply,
    Subgroup.mem_center_iff.mp (P.inl_mem_center m) e, mul_inv_cancel_right]

/-- Over an indiscrete `Γ = ℤ/2`, `1 → ℤ/2 → ℤ/2 → 1 → 1` has no solution: no continuous
surjection onto `ℤ/2` exists, although the identity is a surjective lift.
Catalogue: nt-def-embedding-problem. -/
theorem not_isSolvable_overTrivial_indiscrete : ¬ (overTrivial C2i).IsSolvable := by
  rintro ⟨Φ, ho, hs, -⟩
  rcases (TopologicalSpace.isOpen_top_iff _).mp ho with h | h
  · have h1 : (1 : C2i) ∈ (Φ.ker : Set C2i) := Φ.ker.one_mem
    rw [h] at h1
    exact h1
  · obtain ⟨x, hx⟩ := hs C2.gen
    have hx1 : x ∈ (Φ.ker : Set C2i) := h ▸ Set.mem_univ x
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hx1
    exact C2.gen_ne_one (hx.symm.trans hx1)

/-- The extension `1 → 1 → C2 × C2 → C2 × C2 → 1` (`M` trivial, `π = id`). -/
def idExtension : GroupExtension Unit (C2 × C2) (C2 × C2) where
  inl := 1
  rightHom := MonoidHom.id _
  inl_injective := fun _ _ _ => Subsingleton.elim _ _
  range_inl_eq_ker_rightHom := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩
  rightHom_surjective := Function.surjective_id

/-- The embedding problem for `idExtension` over `Γ = C2 × C2` with `φ = id`. -/
def idProblem : EmbeddingProblem (C2 × C2) Unit (C2 × C2) (C2 × C2) where
  extension := idExtension
  inl_mem_center _ := Subgroup.one_mem _
  proj := MonoidHom.id _
  isOpen_ker_proj := isOpen_discrete _
  proj_surjective := Function.surjective_id

/-- For `1 → 1 → C2 × C2 → C2 × C2 → 1` over `Γ = C2 × C2` with `φ = id`, the identity solves
the problem and the swap does not: it is a continuous surjection with the same kernel as `φ`
(the same field `F`) but induces the wrong identification `Gal(F/K) ≅ G`.
Catalogue: nt-def-embedding-problem. -/
theorem isSolution_id_not_swap :
    idProblem.IsSolution (MonoidHom.id (C2 × C2)) ∧
      ¬ idProblem.IsSolution (MulEquiv.prodComm : C2 × C2 ≃* C2 × C2).toMonoidHom := by
  refine ⟨⟨isOpen_discrete _, Function.surjective_id, MonoidHom.ext fun _ => rfl⟩, ?_⟩
  rintro ⟨-, -, h⟩
  exact C2.gen_ne_one (congrArg Prod.fst (DFunLike.congr_fun h (C2.gen, 1))).symm

/-- With `M = 1` every embedding problem is solvable (`E ≅ G`, take `F'' = F`).
Catalogue: nt-def-embedding-problem. -/
theorem isSolvable_of_subsingleton {Γ M E G : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CommGroup M] [Group E] [Finite E] [Group G] [Subsingleton M]
    (P : EmbeddingProblem Γ M E G) :
    P.IsSolvable := by
  have hinj : Function.Injective P.extension.rightHom := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hr : x ∈ P.extension.inl.range := by
      rw [P.extension.range_inl_eq_ker_rightHom]
      exact hx
    obtain ⟨m, rfl⟩ := hr
    rw [Subsingleton.elim m 1, map_one]
  let e := MulEquiv.ofBijective P.extension.rightHom ⟨hinj, P.extension.rightHom_surjective⟩
  refine ⟨e.symm.toMonoidHom.comp P.proj, ?_, e.symm.surjective.comp P.proj_surjective, ?_⟩
  · have hk : ((e.symm.toMonoidHom.comp P.proj).ker : Set Γ) = P.proj.ker := by
      ext x
      simp [MonoidHom.mem_ker]
    rw [hk]
    exact P.isOpen_ker_proj
  · ext x
    exact MulEquiv.ofBijective_apply_symm_apply _ ⟨hinj, P.extension.rightHom_surjective⟩

/-- `ℤ/4` written multiplicatively. -/
def C4 : Type := Multiplicative (ZMod 4)

instance : CommGroup C4 := inferInstanceAs (CommGroup (Multiplicative (ZMod 4)))
instance : Fintype C4 := inferInstanceAs (Fintype (Multiplicative (ZMod 4)))
instance : DecidableEq C4 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 4)))

/-- `m ↦ 2m : ℤ/2 → ℤ/4`, additively. -/
def twiceHom : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun m => 2 * (m.val : ZMod 4)) (by decide)

/-- Reduction `ℤ/4 → ℤ/2`, additively. -/
def reduceHom : ZMod 4 →+ ZMod 2 :=
  AddMonoidHom.mk' (fun x => (x.val : ZMod 2)) (by decide)

/-- `ℤ/2 → ℤ/4`, `m ↦ 2m`. -/
def C4.inl : C2 →* C4 := AddMonoidHom.toMultiplicative twiceHom

/-- `ℤ/4 → ℤ/2`, reduction mod `2`. -/
def C4.proj : C4 →* C2 := AddMonoidHom.toMultiplicative reduceHom

/-- The nonsplit extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1`. -/
def cyclicExtension : GroupExtension C2 C4 C2 where
  inl := C4.inl
  rightHom := C4.proj
  inl_injective := by decide
  range_inl_eq_ker_rightHom := by
    ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x
    decide
  rightHom_surjective := by decide

/-- The embedding problem for `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1` over `Γ = ℤ/2` with `φ = id`: the
nonsplit central extension of `ℤ/2` by `ℤ/2` over the Galois group of a quadratic field (e.g.
`Gal(ℚ(i)/ℚ)`), asking for a cyclic quartic field containing it.
Catalogue: nt-def-embedding-problem. -/
def cyclicProblem : EmbeddingProblem C2 C2 C4 C2 where
  extension := cyclicExtension
  inl_mem_center _ := Subgroup.mem_center_iff.mpr fun y => mul_comm y _
  proj := MonoidHom.id C2
  isOpen_ker_proj := isOpen_discrete _
  proj_surjective := Function.surjective_id

/-- A solution of the embedding problem restricts to a solution of every local problem (the
necessity half of Milne's Proposition 9.12).
Catalogue: nt-def-local-embedding-problem. -/
theorem isLocallySolvable_of_isSolvable {Γ M E G Gv : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CommGroup M] [Group E] [Finite E] [Group G] [Group Gv]
    [TopologicalSpace Gv] [IsTopologicalGroup Gv]
    (P : EmbeddingProblem Γ M E G) (ι : Gv →ₜ* Γ) (h : P.IsSolvable) : P.IsLocallySolvable ι := by
  obtain ⟨Φ, ho, -, hl⟩ := h
  have hmem : ∀ x, Φ (ι x) ∈ P.decompositionPreimage ι := fun x =>
    ⟨x, (DFunLike.congr_fun hl (ι x)).symm⟩
  refine ⟨(Φ.comp ι.toMonoidHom).codRestrict _ hmem, ?_, ?_⟩
  · have hk : (((Φ.comp ι.toMonoidHom).codRestrict _ hmem).ker : Set Gv) =
        ι ⁻¹' (Φ.ker : Set Γ) := by
      ext x
      simp [MonoidHom.mem_ker]
    rw [hk]
    exact ho.preimage ι.continuous
  · ext x
    exact DFunLike.congr_fun hl (ι x)

/-- For `prodProblem` at `ι = inl : C2 → C2 × C2` (`G_v = G`, `E_v = E` of order `4`, a local group
of order `2`, as at a real place), the local problem is solvable by `g ↦ (1, g)`, though no
surjection onto `E_v` exists.
Catalogue: nt-def-local-embedding-problem. -/
theorem isLocallySolvable_prodProblem_inl :
    prodProblem.IsLocallySolvable (ContinuousMonoidHom.inl C2 C2) :=
  ⟨(MonoidHom.inr C2 C2).codRestrict _ fun g => ⟨g, rfl⟩, isOpen_discrete _,
    MonoidHom.ext fun _ => Subtype.ext rfl⟩

/-- For `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1` with `Γ = G_v = ℤ/2` and `φ = ι = id` (complex conjugation on
`ℚ(i)` at the real place), the local problem has no solution: no element of order `2` of `ℤ/4`
maps to the generator of `ℤ/2`.
Catalogue: nt-def-local-embedding-problem. -/
theorem not_isLocallySolvable_cyclicProblem :
    ¬ cyclicProblem.IsLocallySolvable (ContinuousMonoidHom.id C2) := by
  rintro ⟨Ψ, -, hl⟩
  have h1 : (Ψ C2.gen : C4) * (Ψ C2.gen : C4) = 1 := by
    rw [← Subgroup.coe_mul, ← map_mul, show C2.gen * C2.gen = 1 by decide, map_one,
      Subgroup.coe_one]
  have h2 : C4.proj (Ψ C2.gen : C4) = C2.gen :=
    congrArg Subtype.val (DFunLike.congr_fun hl C2.gen)
  generalize (Ψ C2.gen : C4) = y at h1 h2
  revert y
  decide

end EmbeddingProblem.Sanity
