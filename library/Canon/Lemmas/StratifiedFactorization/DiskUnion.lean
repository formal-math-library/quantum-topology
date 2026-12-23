/-
Disjoint unions of disks are disks.
-/
import Canon.Lemmas.StratifiedFactorization.MemberFibre
import Canon.Lemmas.StratifiedFactorization.MfldSymmetricMonoidal

/-!
# Disjoint unions of disks are disks

The inclusion of a summand in a disjoint union is a strict open embedding, so the basics of the
summands are basics of the union, with disjoint images that cover it.  Hence the coCartesian lifts
by disjoint unions take families of disks to families of disks.

## Main results

* `BManifold.mem_isDisk_of_space_eq_disjointUnion`
* `BManifold.exists_coCartesian_lift_diskFamilies`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology InfinityCat
  Topology.SnglrFam Topology.ConicallySmoothStratifiedSpace Set

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics}

/-- A `B`-manifold whose singular manifold is a disjoint union of those of disks is a disk. -/
theorem mem_isDisk_of_space_eq_disjointUnion {ι : Type} [Fintype ι]
    {X : ι → ConicallySmoothStratifiedSpace} {M : BManifold B}
    (hM : M.space = disjointUnion X) (h : ∀ i, ∃ N : BManifold B, N ∈ IsDisk B ∧ N.space = X i) :
    M ∈ IsDisk B := by
  have hX : ∀ i, ∃ (κ : Type) (_ : Finite κ) (U : κ → Snglr) (f : ∀ k, U k ⟶ Snglr.of (X i)),
      (∀ k, (U k).toSpace.IsBasic) ∧
        Pairwise (fun k l => Disjoint (range (f k).1) (range (f l).1)) ∧
          ⋃ k, range (f k).1 = univ := fun i => by
    obtain ⟨N, hN, hNX⟩ := h i
    rw [← hNX]
    exact hN
  choose κ hκ U f hU hdisj hcov using hX
  have hle : ∀ (i : ι) (x x' : (X i).carrier),
      (disjointUnion X).toStratifiedSpace.strat (pointMk X i x) ≤
        (disjointUnion X).toStratifiedSpace.strat (pointMk X i x') →
      (X i).toStratifiedSpace.strat x ≤ (X i).toStratifiedSpace.strat x' := fun i x x' hx =>
    (posetMk_le_iff X).1 hx
  let g : ∀ p : Σ i, κ i, U p.1 p.2 ⟶ Snglr.of (disjointUnion X) := fun p =>
    ⟨fun z => pointMk X p.1 ((f p.1 p.2).1 z),
      ((isOpenEmbeddingFamily_pointMk (E := Fin 0 → ℝ) X p.1).isConicallySmoothOpenEmbedding
        (inclusionHom X p.1) (fun _ => rfl) (hle p.1)).comp (f p.1 p.2).2⟩
  show ∃ (κ : Type) (_ : Finite κ) (U : κ → Snglr) (f : ∀ k, U k ⟶ Snglr.of M.space),
    (∀ k, (U k).toSpace.IsBasic) ∧
      Pairwise (fun k l => Disjoint (range (f k).1) (range (f l).1)) ∧
        ⋃ k, range (f k).1 = univ
  rw [hM]
  refine ⟨Σ i, κ i, inferInstance, fun p => U p.1 p.2, g, fun p => hU p.1 p.2, ?_, ?_⟩
  · rintro ⟨i, k⟩ ⟨i', k'⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
    obtain rfl : i' = i := congrArg Sigma.fst hz
    have hne' : k ≠ k' := fun e => hne (e ▸ rfl)
    exact disjoint_left.1 (hdisj i' hne') ⟨z, rfl⟩
      ⟨z', sigma_mk_injective (β := fun j => (X j).carrier) hz⟩
  · refine eq_univ_of_forall ?_
    rintro ⟨i, x⟩
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 ((hcov i).symm ▸ mem_univ x)
    exact mem_iUnion.2 ⟨⟨i, k⟩, z, congrArg (pointMk X i) hz⟩

variable {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- A family of disks has, at each member, a disk with that singular manifold. -/
theorem exists_isDisk_of_mem_diskFamilies {X : SnglrFam} {x : (mfldTensor B P) _⦋0⦌}
    (hx : x.base = famVertex X) (h : x ∈ diskFamilies B P) (i : Fin X.card) :
    ∃ N : BManifold B, N ∈ IsDisk B ∧ N.space = (X.mem i).space := by
  have hm : snglrMarkedNerve.forget.app _ (ptVertex X i) =
      snglrTensorNerve.map (𝟙 _) x.base := by
    rw [forget_ptVertex, hx, Functor.map_id_apply]
  exact ⟨(x.lift (𝟙 _) (ptVertex X i) hm).1, h _ hm, congrArg snglrNerve.space
    ((x.over (𝟙 _) (ptVertex X i) hm).trans (member_ptVertex X i))⟩

/-- A family of disjoint unions of disks is a family of disks. -/
theorem mem_diskFamilies_of_base_eq_push {X : SnglrFam} {l : ℕ}
    (α : Fin X.card → Option (Fin l)) {x y : (mfldTensor B P) _⦋0⦌} (hx : x.base = famVertex X)
    (hy : y.base = famVertex (push X α)) (h : x ∈ diskFamilies B P) : y ∈ diskFamilies B P := by
  intro m hm
  obtain ⟨Y, hY⟩ : ∃ Y : SnglrFamPt,
      m = (CoherentNerve.ofNerve SnglrFamPt).app (op ⦋0⦌) (ComposableArrows.mk₀ Y) :=
    ⟨_, eq_ofNerve_mk₀ m⟩
  obtain ⟨Z, j⟩ := Y
  obtain rfl : Z = push X α := famVertex_injective (by
    rw [← forget_ptVertex Z j, ← hy]
    exact ((congrArg (snglrMarkedNerve.forget.app _) hY.symm).trans hm).trans
      (Members.map_id_base y))
  subst hY
  refine mem_isDisk_of_space_eq_disjointUnion (X := fibreMem X α j) ?_ fun i =>
    exists_isDisk_of_mem_diskFamilies hx h i.1
  exact congrArg snglrNerve.space
    ((y.over (𝟙 _) (ptVertex (push X α) j) hm).trans (member_ptVertex (push X α) j))

variable (B P) [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (sHom X Y)]

/-- Maps of index sets lift coCartesianly from families of disks to families of disks. -/
theorem exists_coCartesian_lift_diskFamilies (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = (mfldTensor.proj B P).app _ x) (hx : x ∈ diskFamilies B P) :
    ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧ (mfldTensor.proj B P).app _ e = f ∧
      IsCoCartesianEdge (mfldTensor.proj B P) e ∧ (mfldTensor B P).δ 0 e ∈ diskFamilies B P := by
  obtain ⟨X, hX⟩ : ∃ X : SnglrFam, (toFamilies B P).app _ x = famVertex X := ⟨_, eq_ofNerve_mk₀ _⟩
  have hf' : NFin.δ 1 f = NFin.pt X.card :=
    hf.trans ((congrArg (snglrTensorNerve.proj.app _) hX).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  let e : snglrTensorNerve _⦋1⦌ :=
    (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (pushHom X α))
  have he : IsExhaustive (edgeHom e) := isExhaustive_pushHom X α
  have h01 : (nerve SnglrFam).δ (1 : Fin 2) (ComposableArrows.mk₁ (pushHom X α)) =
      ComposableArrows.mk₀ X := ComposableArrows.ext₀ rfl
  have h00 : (nerve SnglrFam).δ (0 : Fin 2) (ComposableArrows.mk₁ (pushHom X α)) =
      ComposableArrows.mk₀ (push X α) := ComposableArrows.ext₀ rfl
  have he₁ : snglrTensorNerve.δ 1 e = (toFamilies B P).app _ x :=
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 1 _).symm.trans
      (congrArg _ h01)).trans hX.symm
  have he₀ : snglrTensorNerve.δ 0 e = famVertex (push X α) :=
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 0 _).symm.trans
      (congrArg _ h00)
  obtain ⟨e', h₁, h₂⟩ := exists_lift_of_isExhaustiveEdge x e
    (isExhaustiveEdge_of_isExhaustive he) he₁
  refine ⟨e', h₁, ?_, isCoCartesianEdge_of_isExhaustive e' ?_,
    mem_diskFamilies_of_base_eq_push α hX ?_ hx⟩
  · exact (congrArg (snglrTensorNerve.proj.app _) h₂).trans
      (CoherentNerve.toNerveApp_ofNerve_mk₁ _ (pushHom X α))
  · exact (show e'.base = e from h₂) ▸ he
  · exact (congrArg (snglrTensorNerve.δ 0)
      (show (e'.base : snglrTensorNerve _⦋1⦌) = e from h₂)).trans he₀

end BManifold
