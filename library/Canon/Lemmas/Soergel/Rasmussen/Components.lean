import Canon.Lemmas.Soergel.Rasmussen.HomologyPlus

/-!
# Homogeneous components of Koszul chains and of the Koszul homology

A Koszul chain of a complex of graded bimodules has a component in every Hochschild degree
`c`, internal degree `p` and homological degree `b`: its values at the sets of `c` variables,
projected to the part of the complex of bidegree `(p, b)`. The Koszul differential carries the
component of degree `(c + 1, p, b)` of a chain to the component of degree `(c, p + 2, b)` of its
image. Hence the Hochschild homology of degree `(c, p, b)` embeds in the homology of the Koszul
differential on all chains (`HomologyPlus.ofHomogeneous`), and the filtration of the latter by
the Hochschild degree is split by these embeddings.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-! ### Projections to the bigraded parts -/

/-- The projection of a complex of bimodules onto its part of internal degree `p` and
homological degree `b`. -/
def pieceProj (p b : ℤ) : M.carrier →ₗ[k] M.carrier :=
  Internal.proj (fun x : ℤ × ℤ => M.piece x.1 x.2) M.isInternal (p, b)

theorem pieceProj_mem (p b : ℤ) (m : M.carrier) : M.pieceProj p b m ∈ M.piece p b :=
  Internal.proj_mem (fun x : ℤ × ℤ => M.piece x.1 x.2) M.isInternal (p, b) m

theorem pieceProj_of_mem {p b : ℤ} {m : M.carrier} (hm : m ∈ M.piece p b) :
    M.pieceProj p b m = m :=
  Internal.proj_of_mem (fun x : ℤ × ℤ => M.piece x.1 x.2) M.isInternal (i := (p, b)) hm

theorem pieceProj_of_mem_ne {p b p' b' : ℤ} (h : (p, b) ≠ (p', b')) {m : M.carrier}
    (hm : m ∈ M.piece p' b') : M.pieceProj p b m = 0 :=
  Internal.proj_of_mem_ne (fun x : ℤ × ℤ => M.piece x.1 x.2) M.isInternal (i := (p, b))
    (j := (p', b')) h hm

/-- An endomorphism that shifts the bidegree by `(a, e)` carries the projection to the part of
bidegree `(p, b)` to the projection to the part of bidegree `(p + a, b + e)`. -/
theorem pieceProj_map (T : M.carrier →ₗ[k] M.carrier) (a e : ℤ)
    (hT : ∀ p b m, m ∈ M.piece p b → T m ∈ M.piece (p + a) (b + e)) (p b : ℤ) (m : M.carrier) :
    M.pieceProj (p + a) (b + e) (T m) = T (M.pieceProj p b m) := by
  have key : M.pieceProj (p + a) (b + e) ∘ₗ T = T ∘ₗ M.pieceProj p b := by
    refine Internal.ext_of_isInternal (fun x : ℤ × ℤ => M.piece x.1 x.2) M.isInternal ?_
    rintro ⟨p', b'⟩ w hw
    simp only [LinearMap.coe_comp, Function.comp_apply]
    by_cases h : (p, b) = (p', b')
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      subst h1 h2
      rw [M.pieceProj_of_mem (hT _ _ w hw), M.pieceProj_of_mem hw]
    · have h' : (p + a, b + e) ≠ (p' + a, b' + e) := by
        intro heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        exact h (Prod.ext (add_right_cancel h1) (add_right_cancel h2))
      rw [M.pieceProj_of_mem_ne h' (hT _ _ w hw), M.pieceProj_of_mem_ne h hw, map_zero]
  exact LinearMap.congr_fun key m

/-! ### Components of chains -/

/-- The component of a Koszul chain in Hochschild degree `c`, internal degree `p` and
homological degree `b`: its values at the sets of `c` variables, projected to the part of
bidegree `(p, b)`. -/
def chainComp (c p b : ℤ) : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  LinearMap.pi fun I => if (I.card : ℤ) = c then M.pieceProj p b ∘ₗ LinearMap.proj I else 0

theorem chainComp_apply (c p b : ℤ) (f : Finset (Fin n) → M.carrier) (I : Finset (Fin n)) :
    M.chainComp c p b f I = if (I.card : ℤ) = c then M.pieceProj p b (f I) else 0 := by
  rw [chainComp, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem chainComp_mem_koszulChains (c p b : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.chainComp c p b f ∈ M.koszulChains c p b := by
  rw [mem_koszulChains]
  intro I
  rw [chainComp_apply]
  refine ⟨fun hI => ?_, fun hI => ?_⟩
  · rw [if_pos hI]
    exact M.pieceProj_mem p b _
  · rw [if_neg hI]

theorem chainComp_of_mem {c p b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.koszulChains c p b) : M.chainComp c p b f = f := by
  rw [mem_koszulChains] at hf
  funext I
  rw [chainComp_apply]
  by_cases hI : (I.card : ℤ) = c
  · rw [if_pos hI, M.pieceProj_of_mem ((hf I).1 hI)]
  · rw [if_neg hI, (hf I).2 hI]

/-- The Koszul differential carries the component of degree `(c + 1, p, b)` of a chain to the
component of degree `(c, p + 2, b)` of its image. -/
theorem hochschildDiff_chainComp (c p b : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (M.chainComp (c + 1) p b f) = M.chainComp c (p + 2) b (M.hochschildDiff f) := by
  funext J
  rw [chainComp_apply, hochschildDiff_eq, koszulDiff_apply', koszulDiff_apply']
  have hθ : ∀ (i : Fin n) (m : M.carrier),
      M.pieceProj (p + 2) b (M.theta i m) = M.theta i (M.pieceProj p b m) := by
    intro i m
    have := M.pieceProj_map (M.theta i) 2 0 (fun p b m hm => by
      simpa using M.theta_mem i hm) p b m
    simpa using this
  by_cases hJ : (J.card : ℤ) = c
  · rw [if_pos hJ, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc : ((insert i J).card : ℤ) = c + 1 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
      push_cast
      rw [hJ]
    rw [chainComp_apply, if_pos hc, map_zsmul, hθ]
  · rw [if_neg hJ]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hc : ((insert i J).card : ℤ) ≠ c + 1 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
      push_cast
      intro h
      exact hJ (add_right_cancel h)
    rw [chainComp_apply, if_neg hc, map_zero, smul_zero]

/-- The component of a cycle is a cycle. -/
theorem hochschildDiff_chainComp_eq_zero (c p b : ℤ) {f : Finset (Fin n) → M.carrier}
    (hf : M.hochschildDiff f = 0) : M.hochschildDiff (M.chainComp c p b f) = 0 := by
  have h := M.hochschildDiff_chainComp (c - 1) p b f
  rw [sub_add_cancel] at h
  rw [h, hf, map_zero]

/-- The component of degree `(c, p, b)` of a boundary is the boundary of a chain of degree
`(c + 1, p - 2, b)`. -/
theorem chainComp_mem_hochschildBoundaries (c p b : ℤ) {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ LinearMap.range M.hochschildDiff) :
    M.chainComp c p b f ∈ M.hochschildBoundaries c p b := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨M.chainComp (c + 1) (p - 2) b g, M.chainComp_mem_koszulChains _ _ _ g, ?_⟩
  rw [M.hochschildDiff_chainComp, sub_add_cancel]

/-! ### The embedding of Hochschild homology in the total Koszul homology -/

/-- The class in the homology of the Koszul differential on all chains of a Hochschild
homology class of degree `(c, p, b)`. -/
def HomologyPlus.ofHomogeneous (c p b : ℤ) : hochschildHomology M c p b →ₗ[k] M.HomologyPlus :=
  Submodule.mapQ _ _
    (Submodule.inclusion (inf_le_right : M.hochschildCycles c p b ≤ LinearMap.ker M.hochschildDiff))
    (by
      rintro ⟨f, hf⟩ ⟨g, -, hg⟩
      exact ⟨g, hg⟩)

theorem HomologyPlus.ofHomogeneous_mk (c p b : ℤ) (x : ↥(M.hochschildCycles c p b)) :
    HomologyPlus.ofHomogeneous M c p b (hochschildHomology.mk M c p b x) =
      HomologyPlus.mk M ⟨x, (Submodule.mem_inf.mp x.2).2⟩ :=
  rfl

/-- The Hochschild homology of each degree embeds in the homology of the Koszul differential
on all chains. -/
theorem HomologyPlus.ofHomogeneous_injective (c p b : ℤ) :
    Function.Injective (HomologyPlus.ofHomogeneous M c p b) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M c p b x
  rw [HomologyPlus.ofHomogeneous_mk, HomologyPlus.mk_eq_zero_iff] at hx
  rw [hochschildHomology.mk_eq_zero_iff]
  have h := M.chainComp_mem_hochschildBoundaries c p b hx
  rwa [M.chainComp_of_mem (Submodule.mem_inf.mp hf).1] at h

/-! ### The filtration is split by the Hochschild degree -/

variable (N : ℕ)

/-- The chains of Hochschild degree `c` lie in the piece of the chains of total degree `b + c`,
of the weight of their internal degree, and of filtration degree `2 c`. -/
theorem koszulChains_le_chainPiece {c p b t u q : ℤ} (hp : p = u + 2 * (N : ℤ) * c)
    (hb : b + c = t) (hq : q ≤ 2 * c) : M.koszulChains c p b ≤ M.chainPiece N t u q := by
  intro f hf I
  rw [mem_koszulChains] at hf
  by_cases hI : (I.card : ℤ) = c
  · refine ⟨?_, fun h => absurd h (by omega)⟩
    have h1 := (hf I).1 hI
    rwa [hp, ← hI, show b = t - (I.card : ℤ) by omega] at h1
  · rw [(hf I).2 hI]
    exact ⟨zero_mem _, fun _ => rfl⟩

/-- The component of Hochschild degree `c` of a chain of total degree `t` and weight `u` is its
restriction to the sets of `c` variables. -/
theorem chainComp_of_mem_chainPiece {c p b t u q : ℤ} (hp : p = u + 2 * (N : ℤ) * c)
    (hb : b + c = t) {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.chainPiece N t u q)
    (I : Finset (Fin n)) : M.chainComp c p b f I = if (I.card : ℤ) = c then f I else 0 := by
  rw [chainComp_apply]
  by_cases hI : (I.card : ℤ) = c
  · rw [if_pos hI, if_pos hI]
    refine M.pieceProj_of_mem ?_
    have h1 := (hf I).1
    rwa [hI, ← hp, show t - c = b by omega] at h1
  · rw [if_neg hI, if_neg hI]

/-- A chain of filtration degree at least `2 c - 1` minus its component of Hochschild degree
`c` has filtration degree at least `2 c + 2`. -/
theorem sub_chainComp_mem_chainPiece {c p b t u q q' : ℤ} (hp : p = u + 2 * (N : ℤ) * c)
    (hb : b + c = t) (hq : 2 * c - 1 ≤ q) (hq' : q' ≤ 2 * c + 2)
    {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.chainPiece N t u q) :
    f - M.chainComp c p b f ∈ M.chainPiece N t u q' := by
  intro I
  rw [Pi.sub_apply, M.chainComp_of_mem_chainPiece N hp hb hf]
  by_cases hI : (I.card : ℤ) = c
  · rw [if_pos hI, sub_self]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [if_neg hI, sub_zero]
    refine ⟨(hf I).1, fun h => (hf I).2 ?_⟩
    omega

/-- The classes of the cycles of Hochschild degree `c` lie in the step `2 c` of the
filtration. -/
theorem range_ofHomogeneous_le_filtrationN {c p b t u q : ℤ} (hp : p = u + 2 * (N : ℤ) * c)
    (hb : b + c = t) (hq : q ≤ 2 * c) :
    LinearMap.range (HomologyPlus.ofHomogeneous M c p b) ≤ M.filtrationN N t u q := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M c p b x
  rw [HomologyPlus.ofHomogeneous_mk]
  exact (M.mem_filtrationN N).mpr ⟨f,
    M.koszulChains_le_chainPiece N hp hb hq (Submodule.mem_inf.mp hf).1,
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp hf).2, rfl⟩

/-- A step of the filtration of index `2 c - 1` or `2 c` is the sum of the classes of the
cycles of Hochschild degree `c` and of the step of index `2 c + 1` or `2 c + 2`. -/
theorem filtrationN_le_sup {c p b t u q q' : ℤ} (hp : p = u + 2 * (N : ℤ) * c) (hb : b + c = t)
    (hq : 2 * c - 1 ≤ q) (hq' : q' ≤ 2 * c + 2) :
    M.filtrationN N t u q ≤
      LinearMap.range (HomologyPlus.ofHomogeneous M c p b) ⊔ M.filtrationN N t u q' := by
  intro x hx
  obtain ⟨f, hmem, hf, rfl⟩ := (M.mem_filtrationN N).mp hx
  have h1 : M.hochschildDiff (M.chainComp c p b f) = 0 := M.hochschildDiff_chainComp_eq_zero c p b hf
  have h2 : M.hochschildDiff (f - M.chainComp c p b f) = 0 := by rw [map_sub, hf, h1, sub_zero]
  have h3 : M.chainComp c p b f ∈ M.hochschildCycles c p b :=
    Submodule.mem_inf.mpr ⟨M.chainComp_mem_koszulChains c p b f, LinearMap.mem_ker.mpr h1⟩
  have e : HomologyPlus.mk M ⟨f, LinearMap.mem_ker.mpr hf⟩ =
      HomologyPlus.ofHomogeneous M c p b (hochschildHomology.mk M c p b ⟨_, h3⟩) +
        HomologyPlus.mk M ⟨f - M.chainComp c p b f, LinearMap.mem_ker.mpr h2⟩ := by
    rw [HomologyPlus.ofHomogeneous_mk, ← map_add]
    congr 1
    exact Subtype.ext (by simp)
  rw [e]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
    (Submodule.mem_sup_right ((M.mem_filtrationN N).mpr
      ⟨_, M.sub_chainComp_mem_chainPiece N hp hb hq hq' hmem, h2, rfl⟩))

/-- The classes of the cycles of Hochschild degree `c` meet the steps of the filtration of
index greater than `2 c` in zero. -/
theorem disjoint_range_ofHomogeneous_filtrationN {c p b t u q : ℤ}
    (hp : p = u + 2 * (N : ℤ) * c) (hb : b + c = t) (hq : 2 * c < q) :
    Disjoint (LinearMap.range (HomologyPlus.ofHomogeneous M c p b)) (M.filtrationN N t u q) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ hx
  obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M c p b x
  obtain ⟨g, hg, hg0, hfg⟩ := (M.mem_filtrationN N).mp hx
  rw [HomologyPlus.ofHomogeneous_mk] at hfg ⊢
  have h1 : g - f ∈ LinearMap.range M.hochschildDiff := by
    have := (Submodule.Quotient.eq _).mp hfg
    exact this
  have h2 := M.chainComp_mem_hochschildBoundaries c p b h1
  have h3 : M.chainComp c p b g = 0 := by
    funext I
    rw [M.chainComp_of_mem_chainPiece N hp hb hg]
    by_cases hI : (I.card : ℤ) = c
    · rw [if_pos hI]
      exact (hg I).2 (by omega)
    · rw [if_neg hI]
      rfl
  rw [map_sub, h3, zero_sub, M.chainComp_of_mem (Submodule.mem_inf.mp hf).1] at h2
  have h4 : f ∈ LinearMap.range M.hochschildDiff := by
    obtain ⟨y, -, hy⟩ := neg_mem h2
    rw [neg_neg] at hy
    exact ⟨y, hy⟩
  exact (HomologyPlus.mk_eq_zero_iff M _).mpr h4

/-- The pieces of the chains do not jump at the odd filtration degrees. -/
theorem chainPiece_odd (t u c : ℤ) :
    M.chainPiece N t u (2 * c + 1) = M.chainPiece N t u (2 * c + 2) := by
  ext f
  refine forall_congr' fun I => and_congr_right fun _ => ?_
  have : 2 * (I.card : ℤ) < 2 * c + 1 ↔ 2 * (I.card : ℤ) < 2 * c + 2 := by omega
  rw [this]

/-- The filtration does not jump at the odd degrees. -/
theorem filtrationN_odd (t u c : ℤ) :
    M.filtrationN N t u (2 * c + 1) = M.filtrationN N t u (2 * c + 2) := by
  rw [filtrationN, filtrationN, chainPiece_odd]

/-! ### The two parts of the induced differential -/

/-- The map induced on the homology of the Koszul differential by the signed differential of
the complex. -/
def differentialVert : M.HomologyPlus →ₗ[k] M.HomologyPlus :=
  HomologyPlus.map M.vertSigned (isPlusMap_of_anticomm M.hochschildDiff_vertSigned)

/-- The map induced on the homology of the Koszul differential of a balanced complex by the
exterior multiplication by the operators `π_i`. -/
def differentialMinus (h : M.IsBalanced N) : M.HomologyPlus →ₗ[k] M.HomologyPlus :=
  HomologyPlus.map (M.dMinus N) (isPlusMap_of_anticomm (M.hochschildDiff_dMinus N h))

/-- The induced differential is the sum of its two parts. -/
theorem differentialN_eq (h : M.IsBalanced N) :
    M.differentialN N h = M.differentialVert + M.differentialMinus N h := by
  rw [differentialVert, differentialMinus, ← HomologyPlus.map_add]
  exact HomologyPlus.map_congr _ _ fun f => by rw [dTotal, add_comm]

/-- On the classes of the cycles of Hochschild degree `c` the vertical part of the differential
is, up to the sign `(-1)^c`, the map induced on Hochschild homology by the differential of the
complex. -/
theorem differentialVert_ofHomogeneous (c p b b' : ℤ) (hb : b + 1 = b')
    (x : hochschildHomology M c p b) :
    M.differentialVert (HomologyPlus.ofHomogeneous M c p b x) =
      ((-1 : ℤ) ^ c.natAbs) •
        HomologyPlus.ofHomogeneous M c p b' (hochschildHomologyMap M c p b b' hb x) := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M c p b x
  rw [hochschildHomologyMap_mk, HomologyPlus.ofHomogeneous_mk, HomologyPlus.ofHomogeneous_mk,
    differentialVert, HomologyPlus.map_mk, ← map_zsmul]
  congr 1
  refine Subtype.ext (funext fun I => ?_)
  have hf' := (M.mem_koszulChains.mp (Submodule.mem_inf.mp hf).1) I
  change M.vertSigned f I = ((-1 : ℤ) ^ c.natAbs) • M.d (f I)
  rw [vertSigned_apply]
  by_cases hI : (I.card : ℤ) = c
  · rw [← hI, Int.natAbs_natCast]
  · rw [hf'.2 hI, map_zero, smul_zero, smul_zero]

/-- The exterior multiplication by the operators `π_i` carries the classes of the cycles of
Hochschild degree `c` into the step `2 c + 2` of the filtration. -/
theorem differentialMinus_ofHomogeneous_mem (h : M.IsBalanced N) {c p b t t' u q : ℤ}
    (hp : p = u + 2 * (N : ℤ) * c) (hb : b + c = t) (ht : t + 1 = t') (hq : q ≤ 2 * c + 2)
    (x : hochschildHomology M c p b) :
    M.differentialMinus N h (HomologyPlus.ofHomogeneous M c p b x) ∈ M.filtrationN N t' u q := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := hochschildHomology.mk_surjective M c p b x
  rw [HomologyPlus.ofHomogeneous_mk, differentialMinus, HomologyPlus.map_mk]
  have hf1 := (Submodule.mem_inf.mp hf).1
  have hf2 : M.hochschildDiff f = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hf).2
  refine (M.mem_filtrationN N).mpr ⟨M.dMinus N f, ?_,
    (isPlusMap_of_anticomm (M.hochschildDiff_dMinus N h)).1 f hf2, rfl⟩
  have h1 := M.dMinus_mem_chainPiece N (M.koszulChains_le_chainPiece N hp hb le_rfl hf1)
  rw [ht] at h1
  intro I
  refine ⟨(h1 I).1, fun hI => ?_⟩
  rw [dMinus_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hc : ((I.erase i).card : ℤ) ≠ c := by
    rw [Finset.card_erase_of_mem hi]
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  rw [((M.mem_koszulChains.mp hf1) (I.erase i)).2 hc, map_zero, smul_zero]

end BimoduleComplex

end Soergel
