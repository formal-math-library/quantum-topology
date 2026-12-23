import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CellularValues
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Subfunctor

/-!
# Maps of realisations that send cubes to cubes

A based map of realisations that sends each cube to the cube with the same chain, or to the base
point, commutes up to homotopy with the maps from the complexes of the functors on the cube. So it
preserves square values. The inclusion of a subfunctor and the projection to a quotient functor
are such maps.
-/

noncomputable section

open scoped Classical

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex Canon.ModTwoCochain

variable {n k : ℕ} {F F' : BurnsideCubeFunctor n}

/-- The map of free groups on elements given by a partial map. -/
def partialHom {X X' : Type} (g : X → Option X') : (X →₀ ℤ) →+ (X' →₀ ℤ) :=
  ofValues fun x => (g x).elim 0 fun x' => Finsupp.single x' 1

theorem partialHom_apply {X X' : Type} (g : X → Option X') (f : X →₀ ℤ) (y : X') :
    partialHom g f y = f.sum fun x t => if g x = some y then t else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, Finsupp.add_apply, ha, hb, Finsupp.sum_add_index (by simp)]
    intro x _ s t
    split_ifs <;> simp
  | single x t =>
    rw [partialHom, ofValues_single, Finsupp.sum_single_index (by simp)]
    rcases g x with - | x'
    · simp
    · simp [Finsupp.single_apply]

theorem partialHom_apply_of_eq {X X' : Type} {g : X → Option X'} {b : X} {y : X'} (f : X →₀ ℤ)
    (hb : g b = some y) (huniq : ∀ b', g b' = some y → b' = b) : partialHom g f y = f b := by
  rw [partialHom_apply, Finsupp.sum_eq_single b (fun c _ hc => if_neg fun e => hc (huniq c e))
    (fun _ => by simp), if_pos hb]

theorem partialHom_apply_of_forall_ne {X X' : Type} {g : X → Option X'} {y : X'} (f : X →₀ ℤ)
    (hy : ∀ b, g b ≠ some y) : partialHom g f y = 0 := by
  rw [partialHom_apply]
  exact Finset.sum_eq_zero fun b _ => if_neg (hy b)

/-- A based map of realisations that sends each cube to a cube with the same chain or to the base
point, by a partial map of generators that commutes with the spans along morphisms. -/
structure CellularMap (r : SpatialRefinement F k) (r' : SpatialRefinement F' k) where
  /-- The map. -/
  map : C(r.Realization, r'.Realization)
  map_base : map (base r) = base r'
  /-- The partial map of generators. -/
  gen : ∀ v, F.obj v → Option (F'.obj v)
  map_cube : ∀ {v : CubeVertex n} {m q : ℕ} (c : Chain (CubePlus.vertex v) m) (x : F.obj v)
    (h : m + k = q) (y : Fin q → ℝ), map (cubeMap r (CubeIndex.mk c x h) y) =
      (gen v x).elim (base r') fun x' => cubeMap r' (CubeIndex.mk c x' h) y
  edgeImage_gen : ∀ {u v : CubeVertex n} (h : v < u) (x : F.obj u),
    partialHom (gen v) (edgeImage h x) = (gen u x).elim 0 (edgeImage h)

namespace CellularMap

variable {r : SpatialRefinement F k} {r' : SpatialRefinement F' k} (Φ : CellularMap r r')
  {q : ℕ}

/-- The map of the complexes of the functors on the cube. -/
def vertexImage (q : ℕ) : (VertexIndex F k q →₀ ℤ) →+ (VertexIndex F' k q →₀ ℤ) :=
  ofValues fun z => (Φ.gen z.1.1 z.1.2).elim 0 fun x' => Finsupp.single ⟨⟨z.1.1, x'⟩, z.2⟩ 1

/-- The map of the cubical complexes. -/
def cubeImage (q : ℕ) : (CubeIndex F k q →₀ ℤ) →+ (CubeIndex F' k q →₀ ℤ) :=
  ofValues fun z => (Φ.gen z.1.1 z.1.2.2.2).elim 0 fun x' =>
    Finsupp.single (CubeIndex.mk z.1.2.2.1 x' z.2) 1

theorem vertexImage_mapDomain {v : CubeVertex n} (hv : (vertexState v).card + k = q)
    (f : F.obj v →₀ ℤ) :
    Φ.vertexImage q (Finsupp.mapDomain (fun y => (⟨⟨v, y⟩, hv⟩ : VertexIndex F k q)) f) =
      Finsupp.mapDomain (fun y => (⟨⟨v, y⟩, hv⟩ : VertexIndex F' k q))
        (partialHom (Φ.gen v) f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
  | single y t =>
    rw [Finsupp.mapDomain_single, partialHom, vertexImage, ofValues_single, ofValues_single]
    dsimp only
    rcases Φ.gen v y with - | y'
    · simp
    · simp [Finsupp.mapDomain_single]

/-- The map of complexes commutes with the differentials. -/
theorem vertexBoundary_vertexImage (s : VertexIndex F k (q + 1) →₀ ℤ) :
    vertexBoundary F' k q (Φ.vertexImage (q + 1) s) = Φ.vertexImage q (vertexBoundary F k q s) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single z t =>
    rw [← Finsupp.smul_single_one z t]
    simp only [map_zsmul]
    congr 1
    obtain ⟨⟨u, x⟩, hz⟩ := z
    have hR : Φ.vertexImage q (vertexBoundary F k q (Finsupp.single ⟨⟨u, x⟩, hz⟩ 1)) =
        -∑ i : {i // i ∈ vertexState u}, edgeSign u i •
          Finsupp.mapDomain (fun y => (⟨⟨clearBit u i, y⟩, card_clearBit_add hz i⟩ :
            VertexIndex F' k q)) ((Φ.gen u x).elim 0 (edgeImage (clearBit_lt i.2))) := by
      rw [vertexBoundary, ofValues_single, one_smul, vertexBoundaryValue, map_neg, map_sum]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_zsmul, vertexImage_mapDomain, Φ.edgeImage_gen]
    rw [hR, vertexImage, ofValues_single, one_smul]
    dsimp only
    rcases Φ.gen u x with - | x'
    · simp
    · simp only [Option.elim_some]
      rw [vertexBoundary, ofValues_single, one_smul]
      rfl

theorem cubeImage_cubesOver {v : CubeVertex n} (x : F.obj v) {m : ℕ} (h : m + k = q)
    (y : Chain (CubePlus.vertex v) m →₀ ℤ) :
    Φ.cubeImage q (cubesOver x h y) = (Φ.gen v x).elim 0 fun x' => cubesOver x' h y := by
  induction y using Finsupp.induction_linear with
  | zero => cases Φ.gen v x <;> simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]; cases Φ.gen v x <;> simp
  | single c t =>
    rw [cubesOver_single, cubeImage, ofValues_single]
    show t • (Φ.gen v x).elim 0 _ = _
    rcases Φ.gen v x with - | x'
    · exact smul_zero t
    · rw [Option.elim_some, cubesOver_single]
      exact Finsupp.smul_single_one _ t

theorem cubeImage_fundMap (s : VertexIndex F k q →₀ ℤ) :
    Φ.cubeImage q (fundMap F k q s) = fundMap F' k q (Φ.vertexImage q s) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single z t =>
    rw [← Finsupp.smul_single_one z t]
    simp only [map_zsmul]
    rw [fundMap_single, one_smul, cubeImage_cubesOver, vertexImage, ofValues_single, one_smul]
    rcases Φ.gen z.1.1 z.1.2 with - | x'
    · simp
    · simp only [Option.elim_some]
      rw [fundMap_single, one_smul]

/-- The map on chains modulo those at the base point. -/
def push (q : ℕ) : (OffBase (base r) q →₀ ℤ) →+ (OffBase (base r') q →₀ ℤ) :=
  (offBasePart (base r') q).comp ((pushChain Φ.map q).comp (offBaseLift (base r) q))

theorem push_part (c : singularChains r.Realization q) :
    Φ.push q (offBasePart (base r) q c) = offBasePart (base r') q (pushChain Φ.map q c) := by
  rw [← sub_eq_zero, push, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_sub,
    ← map_sub]
  refine offBasePart_eq_zero _ (pushChain_mem_chainsWithin _ ?_
    (offBaseLift_part_sub_mem (base r) c))
  rintro _ rfl
  exact Φ.map_base

theorem offBaseBoundary_push (y : OffBase (base r) (q + 1) →₀ ℤ) :
    offBaseBoundary (base r') q (Φ.push (q + 1) y) = Φ.push q (offBaseBoundary (base r) q y) := by
  rw [← offBasePart_lift (base r) y, push_part, offBaseBoundary_part, offBaseBoundary_part,
    push_part, pushChain_singularBoundary]

/-- The map sends each skeleton into the same skeleton. -/
theorem mapsTo_skeleton (q : ℕ) : Set.MapsTo Φ.map (skeleton r q) (skeleton r' q) := fun w hw => by
  obtain ⟨j, hj, hw⟩ := Set.mem_iUnion₂.1 ((mem_skeleton_iff r).1 hw)
  obtain ⟨a, v, -, rfl⟩ := Set.mem_iUnion.1 hw
  rcases a with ⟨⟨u, m, c, x⟩, h⟩ | hj0
  · show Φ.map (cubeMap r (CubeIndex.mk c x h) _) ∈ _
    rw [Φ.map_cube]
    rcases Φ.gen u x with - | x'
    · exact basePoint_mem_skeleton r' (by omega)
    · exact skeleton_mono r' hj (cubeMap_mem_skeleton r' _ _)
  · show Φ.map (base r) ∈ _
    rw [Φ.map_base]
    exact basePoint_mem_skeleton r' (by omega)

theorem push_mem_skeletonPart {p : ℕ} {y : OffBase (base r) q →₀ ℤ}
    (hy : y ∈ skeletonPart r p q) : Φ.push q y ∈ skeletonPart r' p q := by
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.1 hy
  rw [push_part]
  exact part_mem_skeletonPart r' (pushChain_mem_chainsWithin _ (Φ.mapsTo_skeleton p) hc)

theorem part_pushChain_cellChain (y : CubeIndex F k q →₀ ℤ) :
    offBasePart (base r') q (pushChain Φ.map q (cellChain r q y)) =
      offBasePart (base r') q (cellChain r' q (Φ.cubeImage q y)) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single z t =>
    rw [← Finsupp.smul_single_one z t]
    simp only [map_zsmul]
    congr 1
    obtain ⟨⟨u, m, c, x⟩, h⟩ := z
    rw [cellChain_single, ← pushChain_comp, cubeImage, ofValues_single, one_smul]
    dsimp only
    have hc := fun y : Fin q → ℝ => Φ.map_cube c x h y
    rcases hx : Φ.gen u x with - | x'
    · simp only [hx, Option.elim_none] at hc
      rw [Option.elim_none, map_zero, map_zero]
      exact offBasePart_eq_zero _ (pushChain_mem _ (fun y => hc y) _)
    · simp only [hx, Option.elim_some] at hc
      rw [Option.elim_some, cellChain_single]
      exact congrArg (fun φ => offBasePart (base r') q (pushChain φ q (cubeChain q)))
        (ContinuousMap.ext hc)

variable (hk : 0 < k)

/-- The two ways from the complex of the functor to the chains of the second realisation. -/
def defect (q : ℕ) : (VertexIndex F k q →₀ ℤ) →+ (OffBase (base r') q →₀ ℤ) :=
  (Φ.push q).comp ((realizationHom r hk).f q) -
    ((realizationHom r' hk).f q).comp (Φ.vertexImage q)

theorem defect_mem (s : VertexIndex F k q →₀ ℤ) : Φ.defect hk q s ∈ skeletonPart r' q q := by
  have h := Φ.push_mem_skeletonPart ((stage r hk q).approx (fundMap F k q s))
  have h' := (stage r' hk q).approx (fundMap F' k q (Φ.vertexImage q s))
  rw [map_sub, push_part, part_pushChain_cellChain, cubeImage_fundMap] at h
  have := sub_mem h h'
  rw [sub_sub_sub_cancel_right] at this
  exact this

theorem realizationHom_boundary {G : BurnsideCubeFunctor n} (s : SpatialRefinement G k)
    (y : VertexIndex G k (q + 1) →₀ ℤ) :
    offBaseBoundary (base s) q ((realizationHom s hk).f (q + 1) y) =
      (realizationHom s hk).f q (vertexBoundary G k q y) := by
  rw [← ofBasis_d (hδ := offBaseBoundary_offBaseBoundary (base s)) q ((realizationHom s hk).f _ y),
    ← (realizationHom s hk).comm, ofBasis_d]

theorem defect_boundary (s : VertexIndex F k (q + 1) →₀ ℤ) :
    offBaseBoundary (base r') q (Φ.defect hk (q + 1) s) =
      Φ.defect hk q (vertexBoundary F k q s) := by
  simp only [defect, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, map_sub,
    offBaseBoundary_push, realizationHom_boundary hk, vertexBoundary_vertexImage]

theorem exists_homotopy_lift {H : (VertexIndex F k q →₀ ℤ) →+ (OffBase (base r') (q + 1) →₀ ℤ)}
    (hH : ∀ s, H s ∈ skeletonPart r' q (q + 1))
    (hd : ∀ s, offBaseBoundary (base r') q (H (vertexBoundary F k q s)) =
      Φ.defect hk q (vertexBoundary F k q s))
    (z : VertexIndex F k (q + 1)) :
    ∃ c ∈ skeletonPart r' (q + 1) (q + 2), offBaseBoundary (base r') (q + 1) c =
      Φ.defect hk (q + 1) (Finsupp.single z 1) -
        H (vertexBoundary F k q (Finsupp.single z 1)) := by
  obtain ⟨t, ht, hte⟩ := AddSubgroup.mem_map.1 (sub_mem
    (Φ.defect_mem hk (Finsupp.single z 1))
    (skeletonPart_mono r' q.le_succ (hH (vertexBoundary F k q (Finsupp.single z 1)))))
  have htd : (singularChainComplex r'.Realization).d (q + 1) (q + 1 - 1) t ∈
      chainsWithin {base r'} (q + 1 - 1) := by
    refine mem_chainsWithin_of_offBasePart_eq_zero _ ?_
    show offBasePart (base r') q (singularBoundary r'.Realization q t) = 0
    rw [← offBaseBoundary_part, hte, map_sub, defect_boundary, hd, sub_self]
  obtain ⟨u, hu, hut⟩ := exists_descent r' hk le_rfl ht htd
  refine ⟨_, part_mem_skeletonPart r' hu, ?_⟩
  have h0 := offBasePart_eq_zero (base r') hut
  rw [map_sub, sub_eq_zero] at h0
  rw [offBaseBoundary_part, ← h0, hte]

/-- The two ways are chain homotopic, by chains of low skeleta. -/
theorem exists_homotopy : ∀ q : ℕ,
    ∃ H : (VertexIndex F k q →₀ ℤ) →+ (OffBase (base r') (q + 1) →₀ ℤ),
      (∀ s, H s ∈ skeletonPart r' q (q + 1)) ∧
        (∀ s, offBaseBoundary (base r') q (H (vertexBoundary F k q s)) =
          Φ.defect hk q (vertexBoundary F k q s)) ∧
        ∀ f : Cochain r'.Realization q, f ∈ modTwoCocycles r'.Realization (base r') q →
          IsCellCoboundary ((offBaseValues (base r') q f).comp (Φ.defect hk q))
  | 0 => by
    have := subsingleton_vertexIndex_finsupp (F := F) hk
    refine ⟨0, fun _ => zero_mem _, fun s => ?_, fun f _ => AddMonoidHom.ext fun s => ?_⟩
    · rw [Subsingleton.elim (vertexBoundary F k 0 s) 0]
      simp
    · rw [Subsingleton.elim s 0]
      simp
  | q + 1 => by
    obtain ⟨H, hH, hd, -⟩ := exists_homotopy q
    choose c hc hce using Φ.exists_homotopy_lift hk hH hd
    have key : ∀ s, offBaseBoundary (base r') (q + 1) (ofValues c s) =
        Φ.defect hk (q + 1) s - H (vertexBoundary F k q s) := fun s => by
      induction s using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, ha, hb]
        abel
      | single z t =>
        rw [← Finsupp.smul_single_one z t]
        simp only [map_zsmul, ← zsmul_sub, ofValues_single, one_smul, hce]
    refine ⟨ofValues c, fun s => ?_, fun s => ?_, fun f hf => ?_⟩
    · induction s using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add]; exact add_mem ha hb
      | single z t => rw [ofValues_single]; exact zsmul_mem (hc z) t
    · rw [key, vertexBoundary_vertexBoundary (cubicalBoundary_cubicalBoundary r hk), map_zero,
        sub_zero]
    · refine ⟨(offBaseValues (base r') (q + 1) f).comp H, AddMonoidHom.ext fun s => ?_⟩
      simp only [AddMonoidHom.comp_apply]
      rw [show Φ.defect hk (q + 1) s =
        offBaseBoundary (base r') (q + 1) (ofValues c s) + H (vertexBoundary F k q s) by
        rw [key, sub_add_cancel], map_add, ← ofBasis_d (hδ := offBaseBoundary_offBaseBoundary
        (base r')) (q + 1) (ofValues c s), (mem_modTwoCocycles_iff.1 hf).2, zero_add]

theorem offBaseValues_pullback {f : Cochain r'.Realization q}
    (hf : f ∈ basedCochains r'.Realization (base r') q) :
    offBaseValues (base r) q (pullback Φ.map f) = (offBaseValues (base r') q f).comp (Φ.push q) :=
  Finsupp.addHom_ext fun σ t => by
    rw [← Finsupp.smul_single_one σ t]
    simp only [map_zsmul, AddMonoidHom.comp_apply]
    congr 1
    rw [← offBasePart_toChain (base r) σ, push_part, offBaseValues_part hf, pushChain_toChain,
      evalChain_toChain, offBasePart_toChain]
    show ofValues _ _ = _
    rw [ofValues_single, one_smul]
    rfl

theorem mapsFamily : MapsFamily Φ.map ({{base r}} : Set (Set r.Realization))
    ({{base r'}} : Set (Set r'.Realization)) :=
  mapsFamily_singleton (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 Φ.map_base))

/-- The values of a pulled back cocycle are the pulled back values, up to a coboundary. -/
theorem isCellCoboundary_cellValue_pullback {f : Cochain r'.Realization q}
    (hf : f ∈ modTwoCocycles r'.Realization (base r') q) :
    IsCellCoboundary
      (cellValue r hk (pullback Φ.map f) + (cellValue r' hk f).comp (Φ.vertexImage q)) := by
  obtain ⟨H, -, -, h⟩ := Φ.exists_homotopy hk q
  convert h f hf using 1
  refine AddMonoidHom.ext fun s => ?_
  rw [cellValue, Φ.offBaseValues_pullback (mem_modTwoCocycles_iff.1 hf).1]
  simp only [defect, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
    map_sub, cellValue, CharTwo.sub_eq_add]

include Φ in
theorem isModTwoCycle_vertexImage {z : VertexIndex F k q →₀ ℤ} (hz : IsModTwoCycle z) :
    IsModTwoCycle (Φ.vertexImage q z) := by
  rcases q with - | q
  · trivial
  · intro a
    rw [vertexBoundary_vertexImage]
    exact hz (a.comp (Φ.vertexImage q))

theorem isCellCocycle_comp {c : CellCochain F' k q} (hc : IsCellCocycle c) :
    IsCellCocycle (c.comp (Φ.vertexImage q)) :=
  AddMonoidHom.ext fun s => by
    show c (Φ.vertexImage q (vertexBoundary F k q s)) = 0
    rw [← vertexBoundary_vertexImage]
    exact DFunLike.congr_fun hc _

/-- Square values are natural for cellular maps. -/
theorem squareValue_comp {m : ℕ} {c : CellCochain F' k m} (hc : IsCellCocycle c)
    {z : VertexIndex F k (m + 2) →₀ ℤ} (hz : IsModTwoCycle z) :
    squareValue r hk (c.comp (Φ.vertexImage m)) z =
      squareValue r' hk c (Φ.vertexImage (m + 2) z) := by
  obtain ⟨f, hf, hfc⟩ := exists_cellValue_eq r' hk hc
  have hrel := isRelCocycle_point.2 hf
  have hp := isRelCocycle_point.1 (hrel.pullback Φ.mapsFamily)
  have hfc' : IsCellCoboundary (cellValue r hk (pullback Φ.map f) + c.comp (Φ.vertexImage m)) := by
    have hfc'' : IsCellCoboundary ((cellValue r' hk f + c).comp (Φ.vertexImage m)) := by
      rcases m with - | m
      · rw [show cellValue r' hk f + c = 0 from hfc, AddMonoidHom.zero_comp]
        exact .zero
      · obtain ⟨a, ha⟩ := hfc
        refine ⟨a.comp (Φ.vertexImage m), AddMonoidHom.ext fun s => ?_⟩
        rw [ha]
        simp [vertexBoundary_vertexImage]
    have := (Φ.isCellCoboundary_cellValue_pullback hk hf).add hfc''
    rwa [AddMonoidHom.add_comp, ← add_assoc, add_assoc (cellValue r hk _), ← AddMonoidHom.add_comp,
      show cellValue r' hk f + cellValue r' hk f = 0 from AddMonoidHom.ext fun s =>
        CharTwo.add_self_eq_zero _, AddMonoidHom.zero_comp, add_zero] at this
  rw [squareValue_eq r hk (Φ.isCellCocycle_comp hc) hz hp hfc',
    squareValue_eq r' hk hc (Φ.isModTwoCycle_vertexImage hz) hf hfc]
  have h := (Φ.isCellCoboundary_cellValue_pullback hk
    (isRelCocycle_point.1 hrel.square)).apply_cycle hz
  rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, CharTwo.add_eq_zero] at h
  exact h

end CellularMap

section Splitting

variable {S : ∀ v, Set (F.obj v)} (hS : F.IsStable S) (r : SpatialRefinement F k)

/-- The inclusion of the realisation of a subfunctor. -/
def CellularMap.incl : CellularMap (r.sub hS) r where
  map := (r.splitting hS).incl.hocolimMap
  map_base := rfl
  gen _ x := some x.1
  map_cube _ _ _ _ := rfl
  edgeImage_gen {u v} h x := by
    refine Finsupp.ext fun y => ?_
    show partialHom (fun z : S v => some z.1) (edgeImage h x) y = edgeImage (F := F) h x.1 y
    by_cases hy : y ∈ S v
    · rw [partialHom_apply_of_eq (g := fun z : S v => some z.1) (b := ⟨y, hy⟩) (y := y)
        (edgeImage h x) rfl fun b' e => Subtype.ext (Option.some.inj e)]
      show (Nat.card _ : ℤ) = Nat.card _
      refine congrArg _ (Nat.card_congr
        { toFun := fun a => ⟨a.1.1, congrArg Subtype.val a.2.1, congrArg Subtype.val a.2.2⟩
          invFun := fun a => ⟨⟨a.1, (congrArg (· ∈ S u) a.2.1).mpr x.2⟩, Subtype.ext a.2.1,
            Subtype.ext a.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
    · rw [partialHom_apply_of_forall_ne (g := fun z : S v => some z.1) (y := y) (edgeImage h x)
        fun b e => hy (Set.mem_of_eq_of_mem (Option.some.inj e).symm b.2)]
      have : IsEmpty {a : F.hom u v h // F.src a = x.1 ∧ F.tgt a = y} :=
        ⟨fun a => hy (a.2.2 ▸ hS a.1 (a.2.1.symm ▸ x.2))⟩
      show (0 : ℤ) = Nat.card _
      rw [Nat.card_of_isEmpty, Nat.cast_zero]

open Classical in
/-- The projection to the realisation of a quotient functor. -/
def CellularMap.proj : CellularMap r (r.quot hS) where
  map := (r.splitting hS).proj.hocolimMap
  map_base := rfl
  gen v x := if h : x ∈ S v then none else some ⟨x, h⟩
  map_cube {v m q} c x h y := by
    show (Quot.mk _ (Sum.inl ⟨chainOf c, (timesOf h y,
      (if hx : x ∈ S v then none else some (⟨x, hx⟩ : {z // z ∉ S v})).elim
        (SphereWedge.base : SphereWedge k {z // z ∉ S v})
        fun x' => SphereWedge.mk x' (sphereOf h y))⟩) : (r.quot hS).Realization) = _
    by_cases hx : x ∈ S v
    · simp only [dif_pos hx]
      exact mk_base_eq (r.quot hS) (chainOf c) _
    · simp only [dif_neg hx]
      rfl
  edgeImage_gen {u v} h x := by
    refine Finsupp.ext fun y => ?_
    refine (partialHom_apply_of_eq (b := y.1) _ (dif_neg y.2) fun b' e => ?_).trans ?_
    · by_cases hb : b' ∈ S v
      · simp only [dif_pos hb] at e
        cases e
      · simp only [dif_neg hb] at e
        exact congrArg Subtype.val (Option.some.inj e)
    by_cases hx : x ∈ S u
    · simp only [dif_pos hx]
      have : IsEmpty {a : F.hom u v h // F.src a = x ∧ F.tgt a = y.1} :=
        ⟨fun a => hS.src_notMem a.1 (a.2.2.symm ▸ y.2) (a.2.1.symm ▸ hx)⟩
      show (Nat.card _ : ℤ) = 0
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
    · simp only [dif_neg hx]
      show (Nat.card _ : ℤ) = Nat.card _
      refine congrArg _ (Nat.card_congr
        { toFun := fun a => ⟨⟨a.1, a.2.2.symm ▸ y.2⟩, Subtype.ext a.2.1, Subtype.ext a.2.2⟩
          invFun := fun a => ⟨a.1.1, congrArg Subtype.val a.2.1, congrArg Subtype.val a.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })

end Splitting

end Canon.LinkHomology.RealizationCohomology

end
