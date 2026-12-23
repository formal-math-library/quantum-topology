/-
A truncated cut of the mapping cylinder of a diffeomorphism of closed one-manifolds.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.Skein.FiniteGeneration.ClosedBlock

/-!
# A truncated cut of a mapping cylinder

The bordism attached to a diffeomorphism `f : M ≃ N` of closed oriented one-manifolds is the
cylinder `[0, 1] × M`, whose outgoing end is read through `f`.  The whole cylinder is one band;
cut off at depth `1` at both ends it is `[1 / 3, 2 / 3] × M`.

## Main definitions

* `BordismB.cylinderBand M`: the band `ℝ × M → [0, 1] × M` of the cylinder, which clamps the
  level to `[0, 1]`.

## Main results

* `BordismB.isBand_cylinderBand`: it is a band over the levels `(0, 1)`.
* `BordismB.compl_collars_ofDiffeo`: the complement of the open collars of depths `d` and `d'`
  is the part of the band between the levels `d / (1 + 2 d)` and `1 - d' / (1 + 2 d')`.
* `BordismB.nonempty_truncCut_ofDiffeo`: the mapping cylinder of a diffeomorphism of closed
  oriented one-manifolds has a truncated cut.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The band of the cylinder `[0, 1] × M`: the point `(s, x)` of `ℝ × M` goes to the point over
`x` at the level `s`, clamped to `[0, 1]`. -/
def cylinderBand (M : ClosedOrientedManifold 1) (p : ℝ × M.carrier) : (cylinder M).carrier :=
  (cylinderDiffeomorph M).symm (projIcc 0 1 zero_le_one p.1, p.2)

/-- The cylinder is a band over the levels `(0, 1)`. -/
theorem isBand_cylinderBand (M : ClosedOrientedManifold 1) :
    Skein.IsBand (𝓡∂ 2) (cylinderBand M) (Ioo 0 1) where
  isOpen := isOpen_Ioo
  injOn := by
    rintro ⟨s, x⟩ ⟨hs, -⟩ ⟨s', x'⟩ ⟨hs', -⟩ h
    have h' := (cylinderDiffeomorph M).symm.injective h
    have h1 : (projIcc 0 1 zero_le_one s : ℝ) = projIcc 0 1 zero_le_one s' :=
      congrArg (fun q : Icc (0 : ℝ) 1 × M.carrier => (q.1 : ℝ)) h'
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs), projIcc_of_mem _ (Ioo_subset_Icc_self hs')]
      at h1
    have h2 : x = x' := congrArg (fun q : Icc (0 : ℝ) 1 × M.carrier => q.2) h'
    exact Prod.ext h1 h2
  isLocalDiffeomorphAt := by
    intro p hp
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
        (fun p : ℝ × M.carrier => (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2)) p :=
      isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := M.carrier) isRealCoord_Icc
        (U := Ioo 0 1) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo (φ := id) (ψ := id) contDiffOn_id
        contDiffOn_id (fun t ht _ => ⟨ht, Ioo_subset_Icc_self ht⟩)
        (fun s hs _ => ⟨hs, mem_univ _⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hp
    exact h1.comp (𝓡∂ 2) _ ((cylinderDiffeomorph M).symm.isLocalDiffeomorph _)

/-! ### Levels of the cylinder -/

/-- The level in `[0, 1]` of a point of the cylinder `[0, 1] × M`. -/
def cylinderLevel (M : ClosedOrientedManifold 1) (z : (cylinder M).carrier) : ℝ :=
  ((cylinderDiffeomorph M z).1 : ℝ)

/-- The level of a point of the cylinder lies in `[0, 1]`. -/
theorem cylinderLevel_mem (z : (cylinder M).carrier) : cylinderLevel M z ∈ Icc (0 : ℝ) 1 :=
  (cylinderDiffeomorph M z).1.2

/-- Every point of the cylinder is the point of the band over its second coordinate at its
level. -/
theorem cylinderBand_cylinderLevel (z : (cylinder M).carrier) :
    cylinderBand M (cylinderLevel M z, (cylinderDiffeomorph M z).2) = z := by
  unfold cylinderBand cylinderLevel
  simp only [projIcc_val]
  exact (cylinderDiffeomorph M).symm_apply_apply z

/-- The level of a point of the band of the cylinder. -/
theorem cylinderLevel_cylinderBand {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : M.carrier) :
    cylinderLevel M (cylinderBand M (s, x)) = s := by
  unfold cylinderBand cylinderLevel
  rw [Diffeomorph.apply_symm_apply, projIcc_of_mem _ hs]

/-- The collar profile is increasing on `[0, ∞)`. -/
theorem collarProfile_lt_collarProfile_iff {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    collarProfile t < collarProfile t' ↔ t < t' := by
  unfold collarProfile
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The level of a point of the in-collar of the cylinder. -/
theorem cylinderLevel_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderLevel M ((cylinder M).inCollar p) = collarProfile (halfLineCoord p.1) := by
  show (((cylinderDiffeomorph M) ((cylinderDiffeomorph M).symm (cylinderInCollar M.carrier p))).1
    : ℝ) = _
  rw [Diffeomorph.apply_symm_apply, cylinderInCollar_fst]

/-- The level of a point of the out-collar of the cylinder. -/
theorem cylinderLevel_outCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    cylinderLevel M ((cylinder M).outCollar p) = 1 - collarProfile (halfLineCoord p.1) := by
  show (((cylinderDiffeomorph M) ((cylinderDiffeomorph M).symm (cylinderOutCollar M.carrier p))).1
    : ℝ) = _
  rw [Diffeomorph.apply_symm_apply, cylinderOutCollar_fst]

/-- The in-collar of the cylinder, through the band. -/
theorem inCollar_eq_cylinderBand (p : EuclideanHalfSpace 1 × M.carrier) :
    (cylinder M).inCollar p = cylinderBand M (collarProfile (halfLineCoord p.1), p.2) := by
  rw [← cylinderLevel_inCollar]
  exact (cylinderBand_cylinderLevel _).symm

/-- The out-collar of the cylinder, through the band. -/
theorem outCollar_eq_cylinderBand (p : EuclideanHalfSpace 1 × M.carrier) :
    (cylinder M).outCollar p = cylinderBand M (1 - collarProfile (halfLineCoord p.1), p.2) := by
  rw [← cylinderLevel_outCollar]
  exact (cylinderBand_cylinderLevel _).symm

/-- The points of the in-collar of the cylinder of depth less than `d` are the points of level
less than `d / (1 + 2 d)`. -/
theorem mem_image_inCollar_iff {d : ℝ} (hd : 0 < d) (z : (cylinder M).carrier) :
    z ∈ (cylinder M).inCollar '' {p | p.1.1 0 < d} ↔ cylinderLevel M z < collarProfile d := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [cylinderLevel_inCollar, collarProfile_lt_collarProfile_iff (halfLineCoord_nonneg p.1) hd.le]
    exact hp
  · intro hz
    have hz0 : 0 ≤ cylinderLevel M z := (cylinderLevel_mem z).1
    have hlt : cylinderLevel M z < 1 / 2 := hz.trans (collarProfile_lt_half hd.le)
    have h0 : 0 ≤ collarProfileInv (cylinderLevel M z) := collarProfileInv_nonneg hz0 hlt
    refine ⟨(halfLineMk (collarProfileInv (cylinderLevel M z)), (cylinderDiffeomorph M z).2), ?_, ?_⟩
    · show halfLineCoord (halfLineMk (collarProfileInv (cylinderLevel M z))) < d
      rw [halfLineCoord_mk_of_nonneg h0, ← collarProfile_lt_collarProfile_iff h0 hd.le,
        collarProfile_collarProfileInv hlt]
      exact hz
    · rw [inCollar_eq_cylinderBand, halfLineCoord_mk_of_nonneg h0,
        collarProfile_collarProfileInv hlt]
      exact cylinderBand_cylinderLevel z

/-- The points of the out-collar of the cylinder of depth less than `d` are the points of level
more than `1 - d / (1 + 2 d)`. -/
theorem mem_image_outCollar_iff {d : ℝ} (hd : 0 < d) (z : (cylinder M).carrier) :
    z ∈ (cylinder M).outCollar '' {p | p.1.1 0 < d} ↔
      1 - collarProfile d < cylinderLevel M z := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [cylinderLevel_outCollar, sub_lt_sub_iff_left,
      collarProfile_lt_collarProfile_iff (halfLineCoord_nonneg p.1) hd.le]
    exact hp
  · intro hz
    have hz1 : cylinderLevel M z ≤ 1 := (cylinderLevel_mem z).2
    have hlt : 1 - cylinderLevel M z < 1 / 2 := by
      linarith [collarProfile_lt_half hd.le]
    have h0 : 0 ≤ collarProfileInv (1 - cylinderLevel M z) :=
      collarProfileInv_nonneg (by linarith) hlt
    refine ⟨(halfLineMk (collarProfileInv (1 - cylinderLevel M z)), (cylinderDiffeomorph M z).2),
      ?_, ?_⟩
    · show halfLineCoord (halfLineMk (collarProfileInv (1 - cylinderLevel M z))) < d
      rw [halfLineCoord_mk_of_nonneg h0, ← collarProfile_lt_collarProfile_iff h0 hd.le,
        collarProfile_collarProfileInv hlt]
      linarith
    · rw [outCollar_eq_cylinderBand, halfLineCoord_mk_of_nonneg h0,
        collarProfile_collarProfileInv hlt, sub_sub_cancel]
      exact cylinderBand_cylinderLevel z

/-- **The cylinder cut off at the depths `d` and `d'`**: the complement of the open collars of
these depths is the part of the band between the levels `d / (1 + 2 d)` and
`1 - d' / (1 + 2 d')`. -/
theorem compl_collars_cylinder {d d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    ((cylinder M).inCollar '' {p | p.1.1 0 < d} ∪ (cylinder M).outCollar '' {p | p.1.1 0 < d'})ᶜ =
      cylinderBand M '' (Icc (collarProfile d) (1 - collarProfile d') ×ˢ univ) := by
  ext z
  rw [mem_compl_iff, mem_union, mem_image_inCollar_iff hd, mem_image_outCollar_iff hd', not_or,
    not_lt, not_lt]
  constructor
  · intro hz
    exact ⟨(cylinderLevel M z, (cylinderDiffeomorph M z).2), ⟨hz, mem_univ _⟩,
      cylinderBand_cylinderLevel z⟩
  · rintro ⟨⟨s, x⟩, ⟨⟨hs, hs'⟩, -⟩, rfl⟩
    have h0 := collarProfile_nonneg hd.le
    have h1 := collarProfile_nonneg hd'.le
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hs, hs'.trans (by linarith)⟩
    rw [cylinderLevel_cylinderBand hs01]
    exact ⟨hs, hs'⟩

/-! ### The mapping cylinder -/

variable (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)

/-- The band of the mapping cylinder of `f : M ≃ N`: the band of the cylinder `[0, 1] × M`. -/
def ofDiffeoBand : ℝ × M.carrier → (ofDiffeo f hf).carrier :=
  cylinderBand M

/-- The mapping cylinder is a band over the levels `(0, 1)`. -/
theorem isBand_ofDiffeoBand : Skein.IsBand (𝓡∂ 2) (ofDiffeoBand f hf) (Ioo 0 1) :=
  isBand_cylinderBand M

/-- The in-collar of the mapping cylinder, through the band. -/
theorem ofDiffeo_inCollar_eq (p : EuclideanHalfSpace 1 × M.carrier) :
    (ofDiffeo f hf).inCollar p = ofDiffeoBand f hf (collarProfile (halfLineCoord p.1), p.2) :=
  inCollar_eq_cylinderBand p

/-- The out-collar of the mapping cylinder, through the band. -/
theorem ofDiffeo_outCollar_eq (p : EuclideanHalfSpace 1 × N.carrier) :
    (ofDiffeo f hf).outCollar p =
      ofDiffeoBand f hf (1 - collarProfile (halfLineCoord p.1), f.symm p.2) :=
  outCollar_eq_cylinderBand (p.1, f.symm p.2)

/-- **The mapping cylinder cut off at the depths `d` and `d'`**: the complement of the open
collars of these depths is the part of the band between the levels `d / (1 + 2 d)` and
`1 - d' / (1 + 2 d')`. -/
theorem compl_collars_ofDiffeo {d d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    ((ofDiffeo f hf).inCollar '' {p | p.1.1 0 < d} ∪
        (ofDiffeo f hf).outCollar '' {p | p.1.1 0 < d'})ᶜ =
      ofDiffeoBand f hf '' (Icc (collarProfile d) (1 - collarProfile d') ×ˢ univ) := by
  have hout : (ofDiffeo f hf).outCollar '' {p | p.1.1 0 < d'} =
      (cylinder M).outCollar '' {p | p.1.1 0 < d'} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, f.symm p.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.1, f p.2), hp, ?_⟩
      show (cylinder M).outCollar (p.1, f.symm (f p.2)) = _
      rw [f.symm_apply_apply]
  rw [hout]
  exact compl_collars_cylinder hd hd'

/-- **A truncated cut of the mapping cylinder** of a diffeomorphism `f : M ≃ N` of closed
oriented one-manifolds, at depth `1` at both ends: the closed block of the band between the
levels `1 / 3` and `2 / 3`, for an arc system of `M` and its image under `f`. -/
theorem nonempty_truncCut_ofDiffeo : Nonempty (TruncCut (ofDiffeo f hf)) := by
  obtain ⟨Q, ⟨A⟩⟩ := ClosedOrientedManifold.exists_arcSystem M
  have hlo : collarProfile 1 = 1 / 3 := by norm_num [collarProfile]
  have hJ : Icc (collarProfile 1) (1 - collarProfile 1) ⊆ Ioo (0 : ℝ) 1 := by
    rw [hlo]
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨P, hray, -, hcar, hvlo, hvhi⟩ := (isBand_ofDiffeoBand f hf).exists_closedBlock
    (lo := collarProfile 1) (hi := 1 - collarProfile 1) (by rw [hlo]; norm_num) hJ A
  have h1 : halfLineCoord (halfLineMk 1) = 1 := halfLineCoord_mk_of_nonneg zero_le_one
  exact ⟨{
    depthIn := 1
    depthOut := 1
    depthIn_pos := one_pos
    depthOut_pos := one_pos
    feetIn := Q
    feetOut := f '' Q
    arcsIn := A
    arcsOut := A.map f
    piece := P
    ray_eq_false := hray
    carrier_eq := by rw [hcar, compl_collars_ofDiffeo f hf one_pos one_pos]
    isVertex_inCollar := fun q hq => by
      have e : (ofDiffeo f hf).inCollar (halfLineMk 1, q) =
          ofDiffeoBand f hf (collarProfile 1, q) := by
        rw [ofDiffeo_inCollar_eq, h1]
      rw [e]
      exact hvlo q hq
    isVertex_outCollar := by
      rintro _ ⟨q, hq, rfl⟩
      have e : (ofDiffeo f hf).outCollar (halfLineMk 1, f q) =
          ofDiffeoBand f hf (1 - collarProfile 1, q) := by
        rw [ofDiffeo_outCollar_eq, h1, f.symm_apply_apply]
      rw [e]
      exact hvhi q hq }⟩

end BordismB
