/-
Families of open embeddings out of disjoint unions.
-/
import Canon.Lemmas.Topology.Conical.DisjointUnion

/-!
# Families of open embeddings out of disjoint unions

The inclusions of the summands are constant families of open embeddings.  Families of open
embeddings of the summands whose images are disjoint at every parameter make one map out of the
disjoint union, which is an open embedding over the parameters and is conically smooth with
conically smooth inverse.

## Main results

* `Topology.IsConicallySmoothFamilyOn.of_local`: conical smoothness of families is local.
* `Topology.ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_pointMk`: the inclusions.
* `Topology.ConicallySmoothStratifiedSpace.isOpenEmbedding_copair`,
  `Topology.ConicallySmoothStratifiedSpace.isConicallySmoothFamilyOn_copair`,
  `Topology.ConicallySmoothStratifiedSpace.isConicallySmoothFamilyOn_copair_inverse`: the map out
  of the union.
* `Topology.ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_copair`: it is a family of open
  embeddings.
-/

open Set

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A family that is conically smooth on a set is so on every part of it. -/
theorem IsConicallySmoothFamilyOn.mono {S T : Set (E × X.carrier)}
    {f : E × X.carrier → Y.carrier} (h : IsConicallySmoothFamilyOn E T f) (hST : S ⊆ T) :
    IsConicallySmoothFamilyOn E S f := by
  intro φ hφ ψ hψ g hg
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  refine ((h φ hφ ψ hψ (Function.invFun ψ.map ∘ f ∘ φ.prodMap E)
    fun y hy => Function.invFun_eq hy.2).mono fun y hy => ⟨hST hy.1, hy.2⟩).congr fun y hy => ?_
  exact (Y.str.isOpenEmbedding_map hψ).injective ((hg hy).trans (Function.invFun_eq hy.2).symm)

/-- Conical smoothness of a family is local. -/
theorem IsConicallySmoothFamilyOn.of_local {S : Set (E × X.carrier)}
    {f : E × X.carrier → Y.carrier}
    (h : ∀ z ∈ S, ∃ O, IsOpen O ∧ z ∈ O ∧ IsConicallySmoothFamilyOn E (S ∩ O) f) :
    IsConicallySmoothFamilyOn E S f := by
  intro φ hφ ψ hψ g hg
  have := X.str.compactSpace_link hφ
  refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
  obtain ⟨O, hO, hxO, hOf⟩ := h _ hx.1
  refine ⟨φ.prodMap E ⁻¹' O, hO.preimage (continuous_prodMap hφ), hxO, ?_⟩
  exact (hOf φ hφ ψ hψ g fun y hy => hg ⟨hy.1.1, hy.2⟩).mono
    fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩

namespace ConicallySmoothStratifiedSpace

variable {ι : Type} [Fintype ι] (X : ι → ConicallySmoothStratifiedSpace)

/-- The inclusion of a summand is, as a constant family, a family of open embeddings. -/
theorem isOpenEmbeddingFamily_pointMk (i : ι) :
    IsOpenEmbeddingFamily (X := X i) (Y := disjointUnion X) E fun z => pointMk X i z.2 := by
  refine isOpenEmbeddingFamily_of_charts (X := X i) (Y := disjointUnion X) E (inclusionHom X i) rfl
    (IsOpenEmbedding.sigmaMk (σ := fun j => (X j).carrier)) (fun x x' h => ?_) fun x => ?_
  · exact (posetMk_le_iff X).1 h
  · obtain ⟨φ, hφ, hx⟩ := (X i).str.exists_mem_range_map x
    exact ⟨φ, hφ, hx, push_mem_charts X i hφ⟩

variable {X} {Y : ConicallySmoothStratifiedSpace}

variable (X) in
/-- The map out of the sum given by maps out of the summands. -/
def copair (f : ∀ i, E × (X i).carrier → Y.carrier) (z : E × (disjointUnion X).carrier) :
    Y.carrier :=
  f z.2.1 (z.1, z.2.2)

omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Two images under embeddings of summands only meet for the same summand. -/
theorem fst_eq_of_copair_eq {f : ∀ i, E × (X i).carrier → Y.carrier}
    (hd : ∀ i j, i ≠ j → ∀ t, Disjoint (range fun x => f i (t, x)) (range fun x => f j (t, x)))
    {i j : ι} {t : E} {x : (X i).carrier} {y : (X j).carrier} (h : f i (t, x) = f j (t, y)) :
    i = j := by
  by_contra hne
  exact disjoint_left.1 (hd i j hne t) ⟨x, h⟩ ⟨y, rfl⟩

omit [NormedSpace ℝ E] in
/-- The map out of the union is an open embedding over the parameters. -/
theorem isOpenEmbedding_copair {f : ∀ i, E × (X i).carrier → Y.carrier}
    (hf : ∀ i, IsOpenEmbedding fun z => (z.1, f i z))
    (hd : ∀ i j, i ≠ j → ∀ t, Disjoint (range fun x => f i (t, x)) (range fun x => f j (t, x))) :
    IsOpenEmbedding fun z : E × (disjointUnion X).carrier => (z.1, copair X f z) := by
  have he : ∀ i, IsOpenEmbedding
      fun z : E × (X i).carrier => ((z.1, pointMk X i z.2) : E × (disjointUnion X).carrier) :=
    fun i => IsOpenEmbedding.id.prodMap (IsOpenEmbedding.sigmaMk (σ := fun j => (X j).carrier))
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun z => ?_)
    (fun z z' h => ?_) fun W hW => ?_
  · obtain ⟨t, i, x⟩ := z
    refine ((he i).continuousAt_iff (x := (t, x))).1 ?_
    exact (hf i).continuous.continuousAt
  · obtain ⟨t, i, x⟩ := z
    obtain ⟨t', j, y⟩ := z'
    obtain ⟨ht, hv⟩ := Prod.mk.inj h
    have ht' : t = t' := ht
    subst ht'
    obtain rfl := fst_eq_of_copair_eq hd (show f i (t, x) = f j (t, y) from hv)
    have hxy := congrArg Prod.snd ((hf i).injective (a₁ := (t, x)) (a₂ := (t, y))
      (Prod.ext rfl hv))
    exact Prod.ext rfl (congrArg (pointMk X i) hxy)
  · have himage : (fun z : E × (disjointUnion X).carrier => (z.1, copair X f z)) '' W =
        ⋃ i, (fun z => (z.1, f i z)) '' ((fun z => (z.1, pointMk X i z.2)) ⁻¹' W) := by
      ext w
      constructor
      · rintro ⟨⟨t, i, x⟩, hz, rfl⟩
        exact mem_iUnion.2 ⟨i, (t, x), hz, rfl⟩
      · intro hw
        obtain ⟨i, ⟨t, x⟩, hz, rfl⟩ := mem_iUnion.1 hw
        exact ⟨(t, pointMk X i x), hz, rfl⟩
    rw [himage]
    exact isOpen_iUnion fun i => (hf i).isOpenMap _ (hW.preimage (he i).continuous)

/-- The clause of conical smoothness of a family of open embeddings. -/
theorem smooth_of_isOpenEmbeddingFamily {W Z : ConicallySmoothStratifiedSpace}
    {f : E × W.carrier → Z.carrier} (hf : IsOpenEmbeddingFamily E f) :
    IsConicallySmoothFamilyOn E univ f :=
  hf.2.2.1

/-- The clause of conical smoothness of the inverse of a family of open embeddings. -/
theorem smooth_inverse_of_isOpenEmbeddingFamily {W Z : ConicallySmoothStratifiedSpace}
    {f : E × W.carrier → Z.carrier} (hf : IsOpenEmbeddingFamily E f)
    {k : E × Z.carrier → W.carrier} (hk : ∀ z, k (z.1, f z) = z.2) :
    IsConicallySmoothFamilyOn E (range fun z => (z.1, f z)) k :=
  hf.2.2.2 k hk

/-- The map out of the union is conically smooth. -/
theorem isConicallySmoothFamilyOn_copair {f : ∀ i, E × (X i).carrier → Y.carrier}
    (hf : ∀ i, IsConicallySmoothFamilyOn E univ (f i)) :
    IsConicallySmoothFamilyOn E univ (copair X f) := by
  refine .of_local fun z _ => ?_
  obtain ⟨t, i, x⟩ := z
  have hi := isOpenEmbeddingFamily_pointMk (E := E) X i
  obtain ⟨k, hk⟩ := exists_inverse (X := X i) (Y := disjointUnion X)
    (f := fun z : E × (X i).carrier => pointMk X i z.2) hi.1 fun _ => x
  refine ⟨range fun w : E × (X i).carrier => (w.1, pointMk X i w.2), hi.1.isOpen_range,
    ⟨(t, x), rfl⟩, ?_⟩
  refine (((hf i).comp (smooth_inverse_of_isOpenEmbeddingFamily hi hk)
    (continuousOn_inverse hi.1 hk) fun _ _ => mem_univ _).mono inter_subset_right).congr ?_
  rintro _ ⟨-, w, rfl⟩
  show f i w = f i (w.1, k (w.1, pointMk X i w.2))
  rw [hk w]

/-- The inverse of the map out of the union is conically smooth on the image. -/
theorem isConicallySmoothFamilyOn_copair_inverse {f : ∀ i, E × (X i).carrier → Y.carrier}
    (hf : ∀ i, IsOpenEmbedding fun z => (z.1, f i z))
    (hfk : ∀ i (k : E × Y.carrier → (X i).carrier), (∀ z, k (z.1, f i z) = z.2) →
      IsConicallySmoothFamilyOn E (range fun z => (z.1, f i z)) k)
    {k : E × Y.carrier → (disjointUnion X).carrier} (hk : ∀ z, k (z.1, copair X f z) = z.2) :
    IsConicallySmoothFamilyOn E (range fun z => (z.1, copair X f z)) k := by
  refine .of_local fun w hw => ?_
  obtain ⟨⟨t, i, x⟩, rfl⟩ := hw
  obtain ⟨l, hl⟩ := exists_inverse (hf i) fun _ => x
  refine ⟨range fun z => (z.1, f i z), (hf i).isOpen_range, ⟨(t, x), rfl⟩, ?_⟩
  refine (((smooth_of_isOpenEmbeddingFamily (isOpenEmbeddingFamily_pointMk (E := E) X i)).comp
    (hfk i l hl) (continuousOn_inverse (hf i) hl) fun _ _ => mem_univ _).mono
      inter_subset_right).congr ?_
  rintro _ ⟨-, z, rfl⟩
  show k (z.1, f i z) = pointMk X i (l (z.1, f i z))
  rw [hl z]
  exact hk (z.1, pointMk X i z.2)

/-- Families of open embeddings of the summands with disjoint images at every parameter assemble
to a family of open embeddings of the union: a component lies in one summand. -/
theorem isOpenEmbeddingFamily_copair {f : ∀ i, E × (X i).carrier → Y.carrier}
    (hf : ∀ i, IsOpenEmbeddingFamily E (f i))
    (hd : ∀ i j, i ≠ j → ∀ t, Disjoint (range fun x => f i (t, x)) (range fun x => f j (t, x))) :
    IsOpenEmbeddingFamily (X := disjointUnion X) E (copair X f) := by
  refine Supplements.isOpenEmbeddingFamily_iff.2
    ⟨isOpenEmbedding_copair (fun i => (hf i).1) hd, fun w w' hw => ?_,
      isConicallySmoothFamilyOn_copair fun i => smooth_of_isOpenEmbeddingFamily (hf i),
      fun k hk => isConicallySmoothFamilyOn_copair_inverse (fun i => (hf i).1)
        (fun i l hl => smooth_inverse_of_isOpenEmbeddingFamily (hf i) hl) hk⟩
  obtain ⟨t, i, x⟩ := w
  let m := Sigma.mk (β := fun j => (X j).carrier) i
  have he : IsClopen (range (Prod.map (id : E → E) m)) := by
    rw [range_prodMap, range_id]
    exact isClopen_univ.prod isClopen_range_sigmaMk
  obtain ⟨w', hw', rfl⟩ := (IsInducing.id.prodMap (g := m)
    IsOpenEmbedding.sigmaMk.isInducing).connectedComponent_subset_image he (t, x) hw
  exact ((Supplements.isOpenEmbeddingFamily_iff.1 (hf i)).2.1 _ w' hw').trans
    (posetMk_le_iff X).symm

end ConicallySmoothStratifiedSpace

end Topology
