/-
Tubes along the centre lines of a family of bands, and linking transports.
-/
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.LinkingSign.Defs

/-!
# Tubes along the centre lines of a family of bands

The centre lines of a family of bands in an oriented Hausdorff three-manifold have pairwise
disjoint tubes (`FundamentalGroup.IsTubeMap`), inside any given neighbourhood of the centre
lines.  With the theorem of Seifert and van Kampen for the filling of a solid torus, in the form
of `Canon.Lemmas.Covering.TransportTube`, this gives the two basic facts on linking transports:

* a path transport with values in the signs on the complement of the centre lines is a linking
  transport exactly if its value on the meridian of every one of the tubes is `-1`;
* the product of two linking transports of one family is the restriction of a path transport on
  the whole manifold; hence the push-off sign of a family of bands which is null-homologous
  modulo two does not depend on the linking transport.

## Main definitions and results

* `Skein.tubePoint`: the point of `ℝ³` with given circle and disc coordinates.
* `Skein.isTubeMap_comp_tubePoint`: a tube given by a lattice cover is a tube map.
* `Skein.IsBandFamily.exists_isTubeMap_cores`: pairwise disjoint tubes along the centre lines.
* `Skein.IsBandFamily.isLinkingTransport_iff_of_isTubeMap`: the meridian form of a linking
  transport.
* `Skein.IsBandFamily.exists_pathTransport_comap_eq_mul`: the product of two linking transports
  extends to the manifold.
* `Skein.IsBandFamily.toFun_levelLoop_eq`: a transport with commutative values takes the same
  value on all the level curves of a band.
* `Skein.IsBandFamily.pushOffSign_eq_of_isNull`: the push-off sign of a null family does not
  depend on the linking transport.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

/-- The point of `ℝ³` with circle coordinate `s / 2π` along the first axis and disc coordinate
`w` in the plane of the last two axes. -/
def tubePoint (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 / (2 * Real.pi), q.2.re, q.2.im]

/-- The map `Skein.tubePoint` is continuous. -/
theorem continuous_tubePoint : Continuous tubePoint := by
  unfold tubePoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · simp; fun_prop
  · simp; fun_prop
  · simp; fun_prop

/-- The map `Skein.tubePoint` is open: it has a continuous inverse. -/
theorem isOpenMap_tubePoint : IsOpenMap tubePoint := by
  refine IsOpenMap.of_inverse
    (f' := fun p : EuclideanSpace ℝ (Fin 3) => ((2 * Real.pi) * p 0, (⟨p 1, p 2⟩ : ℂ))) ?_ ?_ ?_
  · have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
        (p 1 : ℂ) + (p 2 : ℂ) * Complex.I := by
      fun_prop
    have h2 : (fun p : EuclideanSpace ℝ (Fin 3) => (⟨p 1, p 2⟩ : ℂ)) =
        fun p : EuclideanSpace ℝ (Fin 3) => (p 1 : ℂ) + (p 2 : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp
    refine Continuous.prodMk (by fun_prop) ?_
    rw [h2]
    exact h1
  · intro p
    ext j
    fin_cases j
    · simp [tubePoint]
    · simp [tubePoint]
    · simp [tubePoint]
  · intro q
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    simp [tubePoint]
    refine Prod.ext ?_ ?_
    · simp; field_simp
    · simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- **A tube given by a lattice cover is a tube map.**  Let `π : ℝ³ → M` be a smooth
orientation-preserving map into an oriented manifold whose fibres are the cosets of the integer
multiples of the first basis vector.  In the coordinates `(s, w) ↦ (s / 2π, re w, im w)` it is
a tube map, with core the image of the first axis. -/
theorem isTubeMap_comp_tubePoint [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    FundamentalGroup.IsTubeMap (π ∘ tubePoint) := by
  have hopen : IsOpenMap π :=
    IsLocalDiffeomorph.isOpenMap (I := 𝓡 3) (J := I) (n := ∞) fun x =>
      CoreTube.isLocalDiffeomorphAt_of_preserves hπ.1 ho x
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨hπ.1.continuous.comp continuous_tubePoint, hopen.comp isOpenMap_tubePoint,
    fun s w => ?_, fun s s' w w' h => ?_⟩
  · refine (hπ.2.2.2 _ _).2 ?_
    have e : tubePoint (s + 2 * Real.pi, w) - tubePoint (s, w) =
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      ext j
      fin_cases j
      · simp [tubePoint]
        field_simp
        ring
      · simp [tubePoint]
      · simp [tubePoint]
    rw [e]
    exact AddSubgroup.mem_zmultiples _
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπ.2.2.2 _ _).1 h)
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hk
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hk
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hk
    simp [tubePoint] at h0 h1 h2
    refine ⟨Complex.ext (by linarith) (by linarith), k, ?_⟩
    field_simp at h0
    linarith

namespace IsBandFamily

variable {b : Fin n → ℝ × ℝ → M}

/-- **Tubes along the centre lines of a family of bands.**  Let `b` be a family of bands in an
oriented Hausdorff three-manifold `M` and `V` an open set containing its centre lines.  There
are tube maps `ν i : ℝ × ℂ → M` with pairwise disjoint images inside `V` such that the core of
`ν i` is the centre line of the `i`-th band: `ν i (2πs, 0) = b i (s, 0)`. -/
theorem exists_isTubeMap_cores [T2Space M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) {V : Set M} (hV : IsOpen V)
    (hbV : coreSet b ⊆ V) :
    ∃ ν : Fin n → ℝ × ℂ → M, (∀ i, FundamentalGroup.IsTubeMap (ν i)) ∧
      Pairwise (fun i j => Disjoint (range (ν i)) (range (ν j))) ∧
      (∀ i, range (ν i) ⊆ V) ∧ ∀ i (s : ℝ), ν i (2 * Real.pi * s, 0) = b i (s, 0) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  -- the centre lines are compact and pairwise disjoint
  have hK : ∀ i, IsCompact (range fun s : ℝ => b i (s, 0)) := by
    intro i
    have hper : Function.Periodic (fun s : ℝ => b i (s, 0)) 1 := fun s => hb.2.1 i s 0
    rw [← hper.image_Icc one_pos 0]
    exact isCompact_Icc.image ((hb.1 i).continuous.comp (by fun_prop))
  have hKd : Pairwise (Disjoint on fun i => range fun s : ℝ => b i (s, 0)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
    exact hij (hb.2.2.2.1 j i s' 0 s 0 h0 h0 hs').1.symm
  have h1 : Pairwise (Disjoint on fun i => 𝓝ˢ (range fun s : ℝ => b i (s, 0))) :=
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hKd hij))
  obtain ⟨W, hW, hWd⟩ := h1.exists_mem_filter_of_disjoint
  -- a tube along each centre line, inside `V` and inside its own neighbourhood
  have key : ∀ i, ∃ π : EuclideanSpace ℝ (Fin 3) → M,
      IsLatticeCover I π
        (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) ∧
      (Manifold.Orientation.euclidean 3).Preserves o π ∧ (∀ s, π !₂[s, 0, 0] = b i (s, 0)) ∧
      range π ⊆ V ∩ interior (W i) := fun i =>
    CoreTube.exists_isLatticeCover_tube o hE (hb.1 i) (hb.2.1 i)
      (fun s => hb.2.2.1 i s 0 h0) (fun s s' h => (hb.2.2.2.1 i i s 0 s' 0 h0 h0 h).2.2)
      (fun s => hb.2.2.2.2 i s 0 h0) (hV.inter isOpen_interior)
      (fun s => ⟨hbV ⟨i, s, rfl⟩,
        subset_interior_iff_mem_nhdsSet.2 (hW i) (mem_range_self s)⟩)
  choose π hπ ho hπb hπV using key
  refine ⟨fun i => π i ∘ tubePoint, fun i => isTubeMap_comp_tubePoint (hπ i) (ho i),
    fun i j hij => ?_, fun i x hx => (hπV i (range_comp_subset_range _ _ hx)).1, fun i s => ?_⟩
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    exact Set.disjoint_left.1 (hWd hij)
      (interior_subset (hπV i (range_comp_subset_range _ _ hx)).2)
      (interior_subset (hπV j (range_comp_subset_range _ _ hx')).2)
  · show π i (tubePoint (2 * Real.pi * s, 0)) = b i (s, 0)
    rw [← hπb i s]
    congr 1
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    ext j
    fin_cases j
    · simp [tubePoint]
    · simp [tubePoint]
    · simp [tubePoint]

section Tubes

variable {ν : Fin n → ℝ × ℂ → M}

omit [TopologicalSpace M] in
/-- The centre lines of a family of bands are the cores of tubes along them. -/
theorem coreSet_eq_iUnion_range (hν : ∀ i (s : ℝ), ν i (2 * Real.pi * s, 0) = b i (s, 0)) :
    coreSet b = ⋃ i, range fun s : ℝ => ν i (s, 0) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  ext x
  simp only [coreSet, mem_ofPred_eq, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, s, rfl⟩
    exact ⟨i, 2 * Real.pi * s, hν i s⟩
  · rintro ⟨i, s, rfl⟩
    refine ⟨i, s / (2 * Real.pi), ?_⟩
    rw [← hν i, mul_div_cancel₀ _ hpi]

omit [TopologicalSpace M] in
/-- A tube along the centre line of a band, disjoint from the tubes along the other centre
lines, misses the other centre lines. -/
theorem range_subset_compl_coreSetOff
    (hd : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hν : ∀ i (s : ℝ), ν i (2 * Real.pi * s, 0) = b i (s, 0)) (i : Fin n) :
    range (ν i) ⊆ (coreSetOff b i)ᶜ := by
  rintro x hx ⟨j, s, hj, rfl⟩
  exact Set.disjoint_left.1 (hd hj) ⟨(2 * Real.pi * s, 0), hν j s⟩ hx

omit [TopologicalSpace M] in
/-- The complement of the other centre lines minus the complement of all centre lines is the
core of the tube along the centre line of the band. -/
theorem compl_coreSetOff_diff_eq
    (hd : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hν : ∀ i (s : ℝ), ν i (2 * Real.pi * s, 0) = b i (s, 0)) (i : Fin n) :
    (coreSetOff b i)ᶜ \ (coreSet b)ᶜ = range fun s : ℝ => ν i (s, 0) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨j, s, rfl⟩ : x ∈ coreSet b := not_not.1 hx'
    have hj : j = i := by
      by_contra hne
      exact hx ⟨j, s, hne, rfl⟩
    subst hj
    exact ⟨2 * Real.pi * s, hν j s⟩
  · rintro ⟨s, rfl⟩
    refine ⟨range_subset_compl_coreSetOff hd hν i (mem_range_self _), fun hx => hx ?_⟩
    refine ⟨i, s / (2 * Real.pi), ?_⟩
    rw [← hν i, mul_div_cancel₀ _ hpi]

/-- The points of a tube along a centre line which are off its core are off all centre lines. -/
theorem apply_mem_compl_coreSet (h : ∀ i, FundamentalGroup.IsTubeMap (ν i))
    (hd : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hν : ∀ i (s : ℝ), ν i (2 * Real.pi * s, 0) = b i (s, 0)) (i : Fin n) (s : ℝ) (w : ℂ)
    (hw : w ≠ 0) : ν i (s, w) ∈ (coreSet b)ᶜ :=
  PathTransport.mem_of_diff_eq_core (h i) (range_subset_compl_coreSetOff hd hν i)
    (compl_coreSetOff_diff_eq hd hν i) s w hw

/-- **The meridian form of a linking transport.**  Let `ν i` be pairwise disjoint tubes along
the centre lines of a family of bands `b` of a Hausdorff manifold.  A path transport with values
in the signs on the complement of the centre lines is a linking transport of `b` exactly if its
value on the meridian `t ↦ ν i (0, e^{2πit})` of every tube is `-1`. -/
theorem isLinkingTransport_iff_of_isTubeMap [T2Space M] (hb : IsBandFamily I b)
    (h : ∀ i, FundamentalGroup.IsTubeMap (ν i))
    (hd : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hν : ∀ i (s : ℝ), ν i (2 * Real.pi * s, 0) = b i (s, 0))
    (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ) :
    IsLinkingTransport b τ ↔
      ∀ i, τ.toFun (PathTransport.meridianPath (h i) (apply_mem_compl_coreSet h hd hν i)) = -1 :=
  forall_congr' fun i =>
    (PathTransport.toFun_meridianPath_eq_neg_one_iff (h i) hb.isClosed_coreSet.isOpen_compl
      (compl_subset_compl.2 (coreSetOff_subset_coreSet b i))
      (range_subset_compl_coreSetOff hd hν i) (compl_coreSetOff_diff_eq hd hν i) τ).symm

end Tubes

/-- **The product of two linking transports extends to the manifold.**  Let `b` be a family of
bands in an oriented Hausdorff three-manifold `M`.  The product of two linking transports of `b`
is the restriction of a path transport on `M`: both have the value `-1` on the meridian of a
tube along every centre line, so the product extends over all centre lines. -/
theorem exists_pathTransport_comap_eq_mul [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b)
    {τ τ' : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ)
    (hτ' : IsLinkingTransport b τ') :
    ∃ ρ : PathTransport M ℤˣ, ρ.comap ⟨Subtype.val, continuous_subtype_val⟩ = τ.mul τ' := by
  obtain ⟨ν, h, hd, -, hν⟩ := hb.exists_isTubeMap_cores o hE isOpen_univ (subset_univ _)
  have hcl : ∀ i, IsClosed (range fun s : ℝ => ν i (s, 0)) := by
    intro i
    have hper : Function.Periodic (fun s : ℝ => ν i (s, 0)) (2 * Real.pi) :=
      fun s => (h i).periodic s 0
    have hc : IsCompact (range fun s : ℝ => ν i (s, 0)) := by
      rw [← hper.image_Icc (by positivity) 0]
      exact isCompact_Icc.image ((h i).continuous.comp (by fun_prop))
    exact hc.isClosed
  refine PathTransport.exists_comap_val_eq_of_tubes_of_eq (coreSet_eq_iUnion_range hν) h hd hcl
    (τ.mul τ') fun i => ⟨_, PathTransport.meridianPath (h i) (apply_mem_compl_coreSet h hd hν i),
      fun s => PathTransport.coe_meridianPath (h i) _ s, ?_⟩
  rw [PathTransport.mul_toFun, (isLinkingTransport_iff_of_isTubeMap hb h hd hν τ).1 hτ i,
    (isLinkingTransport_iff_of_isTubeMap hb h hd hν τ').1 hτ' i]
  rfl

/-- A path transport of the manifold with values in a commutative group takes the same value on
all the level curves `s ↦ b i (s, t)` of a band: they are freely homotopic. -/
theorem toFun_levelLoop_eq (hb : IsBandFamily I b) {A : Type*} [CommGroup A]
    (ρ : PathTransport M A) (i : Fin n) (t t' : ℝ) :
    ρ.toFun (hb.levelLoop i t) = ρ.toFun (hb.levelLoop i t') := by
  let K : C(unitInterval × unitInterval, M) :=
    ⟨fun x => b i ((x.1 : ℝ), t + (x.2 : ℝ) * (t' - t)),
      (hb.1 i).continuous.comp (by fun_prop)⟩
  have key := ρ.along_square K
  have hbot : ρ.along ⟨fun s => K (s, 0), by fun_prop⟩ = ρ.toFun (hb.levelLoop i t) := by
    refine ρ.along_eq _ _ fun s => ?_
    show b i ((s : ℝ), t + ((0 : unitInterval) : ℝ) * (t' - t)) = b i (s, t)
    rw [Icc.coe_zero, zero_mul, add_zero]
  have htop : ρ.along ⟨fun s => K (s, 1), by fun_prop⟩ = ρ.toFun (hb.levelLoop i t') := by
    refine ρ.along_eq _ _ fun s => ?_
    show b i ((s : ℝ), t + ((1 : unitInterval) : ℝ) * (t' - t)) = b i (s, t')
    rw [Icc.coe_one, one_mul, add_sub_cancel]
  have hside : ρ.along ⟨fun r => K (1, r), by fun_prop⟩ =
      ρ.along ⟨fun r => K (0, r), by fun_prop⟩ := by
    refine ρ.along_congr fun r => ?_
    show b i (((1 : unitInterval) : ℝ), _) = b i (((0 : unitInterval) : ℝ), _)
    have h := hb.2.1 i 0 (t + (r : ℝ) * (t' - t))
    rw [zero_add] at h
    rw [Icc.coe_one, Icc.coe_zero, h]
  rw [hbot, htop, hside, mul_comm] at key
  exact mul_left_cancel key

/-- **The push-off sign of a null family does not depend on the linking transport.**  Let `b` be
a family of bands in an oriented Hausdorff three-manifold `M` whose centre lines are
null-homologous modulo two, taken together.  Any two linking transports of `b` have the same
push-off sign: their product is the restriction of a transport of `M`, whose values on the
upper edges are its values on the centre lines, with product `1`. -/
theorem pushOffSign_eq_of_isNull [T2Space M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (hnull : hb.IsNull)
    {τ τ' : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ)
    (hτ' : IsLinkingTransport b τ') : hb.pushOffSign τ = hb.pushOffSign τ' := by
  obtain ⟨ρ, hρ⟩ := hb.exists_pathTransport_comap_eq_mul o hE hτ hτ'
  have hprod : hb.pushOffSign τ * hb.pushOffSign τ' = 1 := by
    rw [pushOffSign, pushOffSign, ← Finset.prod_mul_distrib, ← hnull ρ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← PathTransport.mul_toFun, ← hρ, ← hb.toFun_levelLoop_eq ρ i 1 0]
    exact ρ.toFun_congr _ _ fun s => rfl
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at hprod
  exact hprod

end IsBandFamily

end Skein
