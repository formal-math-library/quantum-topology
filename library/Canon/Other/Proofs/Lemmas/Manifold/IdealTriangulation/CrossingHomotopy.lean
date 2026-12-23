import Canon.Other.Proofs.Lemmas.Manifold.ArcDoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CornerWalk
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLift
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Push
import Canon.Other.Proofs.Lemmas.Skein.SeedCompatibility
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Topology.Subpath

/-!
# Paths across the same sides are homotopic

Two paths in the punctured surface that run through the faces across the same sides are homotopic,
the ends sliding in the edges they start and stop at: in each face both lift to the triangle less
its vertices, which is convex.

## Main results

* `Path.exists_sliding_homotopy`: a homotopy rel ends of a square gives one with ends in a set.
* `Canon.IdealTriangulation.TurnsAcross.homotopic`: the square in one face.
* `Canon.IdealTriangulation.CrossesAlong.homotopic`: the square along a walk.
-/

noncomputable section

open Set Filter Function
open scoped Topology unitInterval

/-- If the square with sides `p`, `η₁`, `η₀`, `p'` is null homotopic, and `η₀`, `η₁` run in `B`,
then `p` is homotopic to `p'` with the ends moving in `B`. -/
theorem Path.exists_sliding_homotopy {Y : Type*} [TopologicalSpace Y] {B : Set Y} {x x' y y' : Y}
    {p : Path x y} {p' : Path x' y'} {η₀ : Path x x'} {η₁ : Path y y'} (h₀ : ∀ u, η₀ u ∈ B)
    (h₁ : ∀ u, η₁ u ∈ B) (h : (p.trans η₁).Homotopic (η₀.trans p')) :
    ∃ H : ℝ × ℝ → Y, Continuous H ∧ (∀ u, H (0, u) = p.extend u) ∧
      (∀ u, H (1, u) = p'.extend u) ∧ ∀ s, H (s, 0) ∈ B ∧ H (s, 1) ∈ B := by
  set P : C(I, Y) → Prop := fun g => g 0 ∈ B ∧ g 1 ∈ B
  have hx : x ∈ B := η₀.source ▸ h₀ 0
  have hy : y ∈ B := η₁.source ▸ h₁ 0
  have hx' : x' ∈ B := η₀.target ▸ h₀ 1
  have hy' : y' ∈ B := η₁.target ▸ h₁ 1
  have rel : ∀ {a b : Y} {g g' : Path a b}, a ∈ B → b ∈ B → g.Homotopic g' →
      g.toContinuousMap.HomotopicWith g'.toContinuousMap P := fun {a b g g'} ha hb hg => by
    obtain ⟨F⟩ := hg
    exact ⟨{ toHomotopy := F.toHomotopy
             prop' := fun t => ⟨show F (t, 0) ∈ B from (F.source t).symm ▸ ha,
               show F (t, 1) ∈ B from (F.target t).symm ▸ hb⟩ }⟩
  -- the ends are carried along `η₀` and `η₁`
  set μ : ∀ s : I, Path (η₀ s) (η₁ s) := fun s =>
    ((η₀.subpath s 0).cast rfl η₀.source.symm).trans
      (p.trans ((η₁.subpath 0 s).cast η₁.source.symm rfl))
  have hμ : Continuous ↿μ := Path.trans_continuous_family _
    (η₀.subpath_continuous_family.comp
      (by fun_prop : Continuous fun q : I × I => (q.1, (0 : I), q.2)))
    _ (Path.trans_continuous_family _ (p.continuous.comp continuous_snd) _
      (η₁.subpath_continuous_family.comp
        (by fun_prop : Continuous fun q : I × I => ((0 : I), q.1, q.2))))
  have hslide : (μ 0).toContinuousMap.HomotopicWith (μ 1).toContinuousMap P :=
    ⟨{  toFun := fun q => μ q.1 q.2
        continuous_toFun := hμ
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl
        prop' := fun t => ⟨show μ t 0 ∈ B from (μ t).source.symm ▸ h₀ t,
          show μ t 1 ∈ B from (μ t).target.symm ▸ h₁ t⟩ }⟩
  have hstart : p.toContinuousMap.HomotopicWith (μ 0).toContinuousMap P := by
    have e : (μ 0).cast η₀.source.symm η₁.source.symm =
        (Path.refl x).trans (p.trans (Path.refl y)) := by
      ext u
      simp [μ, Path.trans_apply]
    have h := rel hx hy ((Path.Homotopic.refl_trans p).symm.trans (Path.Homotopic.hcomp
      (Path.Homotopic.refl _) (Path.Homotopic.trans_refl p).symm))
    rw [← e] at h
    exact h
  have hstop : (μ 1).toContinuousMap.HomotopicWith p'.toContinuousMap P := by
    have e : (μ 1).cast η₀.target.symm η₁.target.symm = η₀.symm.trans (p.trans η₁) := by
      ext u
      simp [μ, Path.trans_apply, Path.subpath, Icc.convexComb]
      rfl
    have h := rel hx' hy' (((Path.Homotopic.refl η₀.symm).hcomp h).trans
      ((Path.Homotopic.trans_assoc _ _ _).symm.trans
        (((Path.Homotopic.symm_trans η₀).hcomp (Path.Homotopic.refl p')).trans
          (Path.Homotopic.refl_trans p'))))
    rw [← e] at h
    exact h
  obtain ⟨F⟩ := hstart.trans (hslide.trans hstop)
  refine ⟨fun q => F (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2),
    F.continuous.comp (by fun_prop), fun u => ?_, fun u => ?_, fun s => ?_⟩
  · simp only [projIcc_left]
    exact F.apply_zero _
  · simp only [projIcc_right]
    exact F.apply_one _
  · simp only [projIcc_left, projIcc_right]
    exact F.prop _

namespace Canon

variable {S : MarkedSurface}

/-- Two paths in the punctured surface that lift to one convex set with the same ends are
homotopic. -/
lemma homotopic_of_convex_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) {Φ : E → S.carrier} (hΦ : ContinuousOn Φ C)
    (hΦm : ∀ z ∈ C, Φ z ∈ S.punctured) {x y : S.punctured} {p q : Path x y} {z z' : I → E}
    (hz : Continuous z) (hz' : Continuous z') (hzC : ∀ u, z u ∈ C) (hzC' : ∀ u, z' u ∈ C)
    (hp : ∀ u, Φ (z u) = p u) (hq : ∀ u, Φ (z' u) = q u) (h0 : z 0 = z' 0) (h1 : z 1 = z' 1) :
    p.Homotopic q := by
  have hmem : ∀ r : I × I, (1 - (r.1 : ℝ)) • z r.2 + (r.1 : ℝ) • z' r.2 ∈ C := fun r =>
    hC (hzC _) (hzC' _) (sub_nonneg.2 r.1.2.2) r.1.2.1 (sub_add_cancel _ _)
  refine ⟨{ toFun := fun r => ⟨_, hΦm _ (hmem r)⟩
            continuous_toFun := ((hΦ.comp_continuous (by fun_prop) hmem).subtype_mk _)
            map_zero_left := fun u => Subtype.ext (by simp [hp])
            map_one_left := fun u => Subtype.ext (by simp [hq])
            prop' := fun s u hu => Subtype.ext ?_ }⟩
  rcases hu with rfl | rfl
  · show Φ _ = _
    rw [← h0, ← add_smul, sub_add_cancel, one_smul, hp]
    rfl
  · show Φ _ = _
    rw [← h1, ← add_smul, sub_add_cancel, one_smul, hp]
    rfl

namespace IdealArc

variable (a : IdealArc S)

/-- Any two points of an open arc are joined by a path in it. -/
lemma exists_path_inner {x y : S.punctured} (hx : (x : S.carrier) ∈ a.inner)
    (hy : (y : S.carrier) ∈ a.inner) : ∃ η : Path x y, ∀ u, (η u : S.carrier) ∈ a.inner := by
  obtain ⟨r, hr, hrx⟩ := hx
  obtain ⟨r', hr', hry⟩ := hy
  have hmem : ∀ u : I, (1 - (u : ℝ)) • r + (u : ℝ) • r' ∈ Ioo (0 : ℝ) 1 := fun u =>
    convex_Ioo 0 1 hr hr' (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)
  refine ⟨⟨⟨fun u => ⟨a.toFun ((1 - (u : ℝ)) • r + (u : ℝ) • r'), a.notMem_marked _ (hmem u)⟩,
    ((a.continuousOn.mono Ioo_subset_Icc_self).comp_continuous (by fun_prop) hmem).subtype_mk _⟩,
    Subtype.ext (by simpa using hrx), Subtype.ext (by simpa using hry)⟩,
    fun u => ⟨_, hmem u, rfl⟩⟩

end IdealArc

namespace IdealTriangulation

variable (T : IdealTriangulation S)

/-- A path in an edge lifts to any side of a face glued to it. -/
lemma exists_side_lift (f : Fin T.numFaces) (k : Fin 3) {x y : S.punctured} (η : Path x y)
    (hη : ∀ u, (η u : S.carrier) ∈ (T.edge (T.side f k)).inner) :
    ∃ ζ : I → EuclideanPlane, Continuous ζ ∧
      ∀ u, ζ u ∈ stdTriangleSide k ∧ T.face f (ζ u) = η u := by
  set R := range fun u => (η u : S.carrier)
  have hR : IsClosed R :=
    (isCompact_range (continuous_subtype_val.comp η.continuous)).isClosed
  set K := sidePath k '' Icc (0 : ℝ) 1 ∩ (stdTriangle ∩ T.face f ⁻¹' R)
  have hKsub : K ⊆ stdTriangleSide k := by
    rintro _ ⟨⟨r, hr, rfl⟩, hz, u, hu⟩
    have hnv : ∀ n, sidePath k r ≠ stdTriangleVertex n := fun n hn => by
      have hm := (T.face_mem_marked_iff (f := f) hz).2 ⟨n, hn.symm⟩
      rw [← hu] at hm
      exact (η u).2 hm
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr'
    · exact absurd (by simp [sidePath]) (hnv k)
    · exact absurd (by simp [sidePath]) (hnv (k + 1))
    · exact sidePath_image k ▸ mem_image_of_mem _ hr'
  have hKc : IsCompact K := (isCompact_Icc.image (continuous_sidePath k)).inter_right
    ((T.face_continuousOn f).preimage_isClosed_of_isClosed isCompact_stdTriangle.isClosed hR)
  have hKf : ContinuousOn (T.face f) K := (T.face_continuousOn f).mono fun z hz => hz.2.1
  have hKi : InjOn (T.face f) K := (T.face_side f k).injOn.mono hKsub
  have hmem : ∀ u, (η u : S.carrier) ∈ T.face f '' K := fun u => by
    obtain ⟨z, hz, hzu⟩ := (T.face_side f k).surjOn (hη u)
    exact ⟨z, ⟨image_mono Ioo_subset_Icc_self ((sidePath_image k).symm ▸ hz),
      stdTriangleSide_subset k hz, u, hzu.symm⟩, hzu⟩
  exact ⟨fun u => invFunOn (T.face f) K (η u), (continuousOn_invFunOn hKc hKf hKi).comp_continuous
    (continuous_subtype_val.comp η.continuous) hmem,
    fun u => ⟨hKsub (invFunOn_mem (hmem u)), invFunOn_eq (hmem u)⟩⟩

variable {T} {γ γ' : ℝ → S.carrier} {a b a' b' : ℝ} {s h : Fin T.numFaces × Fin 3}

/-- A path across a face is the image of a path in the triangle between the two sides. -/
lemma TurnsAcross.exists_lift (hr : T.TurnsAcross γ a b s h) (hγ : ContinuousOn γ (Icc a b)) :
    ∃ z : ℝ → EuclideanPlane, ContinuousOn z (Icc a b) ∧
      (∀ u ∈ Icc a b, z u ∈ truncatedTriangle ∧ T.face s.1 (z u) = γ u) ∧
      z a ∈ stdTriangleSide s.2 ∧ z b ∈ stdTriangleSide h.2 := by
  set g := fun u => invFunOn (T.face s.1) stdTriangleInterior (γ u)
  have hg : ∀ u ∈ Ioo a b, g u ∈ stdTriangleInterior ∧ T.face s.1 (g u) = γ u := fun u hu =>
    ⟨invFunOn_mem (hr.mapsTo hu), invFunOn_eq (hr.mapsTo hu)⟩
  have hgc : ContinuousOn g (Ioo a b) :=
    (T.continuousOn_invFunOn_face s.1).comp (hγ.mono Ioo_subset_Icc_self) hr.mapsTo
  -- at an end the lift tends to the point of the side
  have hend : ∀ (k : Fin 3) (r : ℝ) (F : Filter ℝ), r ∈ Icc a b → F ≤ 𝓝[Icc a b] r →
      (∀ᶠ u in F, u ∈ Ioo a b) → γ r ∈ (T.edge (T.side s.1 k)).inner →
      (∀ᶠ u in F, γ u ∈ T.face s.1 '' stdTriangleSector k) →
      ∃ w ∈ stdTriangleSide k, T.face s.1 w = γ r ∧ Tendsto g F (𝓝 w) := by
    intro k r F hrI hle hIoo hin hsec
    obtain ⟨w, hw, hwr⟩ := (T.face_side s.1 k).surjOn hin
    refine ⟨w, hw, hwr, (isCompact_stdTriangleClosedSector k).tendsto_nhds_of_unique_mapClusterPt
      ?_ fun y hy hcl => ?_⟩
    · filter_upwards [hIoo, hsec] with u hu ⟨v, hv, hvu⟩
      obtain ⟨-, e⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset (hg u hu).1) hv.1
        ((hg u hu).2.trans hvu.symm)
      exact e ▸ stdTriangleSector_subset_closedSector k hv
    · have hle' : F ≤ 𝓝[Ioo a b] r :=
        le_inf (hle.trans inf_le_left) (le_principal_iff.2 hIoo)
      have hy' : (⟨y, hy.1⟩ : stdTriangle).1 = y := rfl
      have hcont := (hγ r hrI).tendsto.mono_left hle
      -- the value at the cluster point is the limit of the path
      have hyr : T.face s.1 y = γ r := by
        have h1 : MapClusterPt (T.face s.1 y) F (T.face s.1 ∘ g) :=
          hcl.tendsto_comp' (show Tendsto (T.face s.1) (𝓝 y ⊓ F.map g) (𝓝 (T.face s.1 y)) from
            ((T.face_continuousOn s.1) y hy.1).mono_left (inf_le_inf_left _ (le_principal_iff.2
              (mem_map.2 (hIoo.mono fun u hu => stdTriangleInterior_subset (hg u hu).1)))))
        have h2 : Tendsto (T.face s.1 ∘ g) F (𝓝 (γ r)) :=
          hcont.congr' (hIoo.mono fun u hu => ((hg u hu).2).symm)
        exact eq_of_nhds_neBot (h1.clusterPt.neBot.mono (inf_le_inf_left _ h2))
      obtain ⟨l, hl, hle⟩ := T.exists_side_of_face_mem_inner hy.1 (hyr ▸ hin)
      obtain rfl := eq_of_mem_side_of_mem_closedSector hl hy
      exact (T.face_side s.1 l).injOn hl hw (hyr.trans hwr.symm)
  obtain ⟨za, hza, hzaγ, hta⟩ := hend s.2 a (𝓝[>] a) (left_mem_Icc.2 hr.lt.le)
    ((nhdsWithin_Ioc_eq_nhdsGT hr.lt).symm.trans_le (nhdsWithin_mono _ Ioc_subset_Icc_self))
    (Ioo_mem_nhdsGT hr.lt) hr.left_mem hr.left_sector
  obtain ⟨zb, hzb, hzbγ, htb⟩ := hend h.2 b (𝓝[<] b) (right_mem_Icc.2 hr.lt.le)
    ((nhdsWithin_Ico_eq_nhdsLT hr.lt).symm.trans_le (nhdsWithin_mono _ Ico_subset_Icc_self))
    (Ioo_mem_nhdsLT hr.lt) (hr.fst_eq ▸ hr.right_mem) (hr.fst_eq ▸ hr.right_sector)
  have hea := eq_lim_at_left_extendFrom_Ioo hr.lt hta
  have heb := eq_lim_at_right_extendFrom_Ioo hr.lt htb
  refine ⟨extendFrom (Ioo a b) g, continuousOn_Icc_extendFrom_Ioo hgc hta htb, fun u hu => ?_,
    hea ▸ hza, heb ▸ hzb⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu
  · exact hea.symm ▸ ⟨stdTriangleSide_subset_truncatedTriangle _ hza, hzaγ⟩
  · exact heb.symm ▸ ⟨stdTriangleSide_subset_truncatedTriangle _ hzb, hzbγ⟩
  · rw [extendFrom_eq (by rw [closure_Ioo hr.lt.ne]; exact Ioo_subset_Icc_self hu) (hgc u hu)]
    exact ⟨stdTriangleInterior_subset_truncatedTriangle (hg u hu).1, (hg u hu).2⟩

/-- **Across one face two paths between the same sides bound a square.** -/
lemma TurnsAcross.homotopic (hr : T.TurnsAcross γ a b s h) (hγ : ContinuousOn γ (Icc a b))
    (hr' : T.TurnsAcross γ' a' b' s h) (hγ' : ContinuousOn γ' (Icc a' b'))
    {x y x' y' : S.punctured} {p : Path x y} {p' : Path x' y'}
    (hp : ∀ u : I, (p u : S.carrier) = γ (a + u * (b - a)))
    (hp' : ∀ u : I, (p' u : S.carrier) = γ' (a' + u * (b' - a')))
    {η₀ : Path x x'} {η₁ : Path y y'}
    (h₀ : ∀ u, (η₀ u : S.carrier) ∈ (T.edge (T.side s.1 s.2)).inner)
    (h₁ : ∀ u, (η₁ u : S.carrier) ∈ (T.edge (T.side h.1 h.2)).inner) :
    (p.trans η₁).Homotopic (η₀.trans p') := by
  obtain ⟨z, hzc, hz, hza, hzb⟩ := hr.exists_lift hγ
  obtain ⟨z', hzc', hz', hza', hzb'⟩ := hr'.exists_lift hγ'
  obtain ⟨ζ₀, hζ₀, h₀⟩ := T.exists_side_lift s.1 s.2 η₀ h₀
  obtain ⟨ζ₁, hζ₁, h₁⟩ := T.exists_side_lift h.1 h.2 η₁ h₁
  rw [← hr.fst_eq] at h₁
  have htime : ∀ {a b : ℝ}, a ≤ b → ∀ u : I, a + u * (b - a) ∈ Icc a b := fun hab u =>
    ⟨le_add_of_nonneg_right (mul_nonneg u.2.1 (sub_nonneg.2 hab)),
      by nlinarith [u.2.2, sub_nonneg.2 hab]⟩
  have hinj := fun k => (T.face_side s.1 k).injOn
  have ea : ζ₀ 0 = z a := hinj _ (h₀ 0).1 hza (by
    rw [(h₀ 0).2, (hz a (left_mem_Icc.2 hr.lt.le)).2, η₀.source, ← p.source, hp]; simp)
  have ea' : ζ₀ 1 = z' a' := hinj _ (h₀ 1).1 hza' (by
    rw [(h₀ 1).2, (hz' a' (left_mem_Icc.2 hr'.lt.le)).2, η₀.target, ← p'.source, hp']; simp)
  have eb : ζ₁ 0 = z b := hinj _ (h₁ 0).1 hzb (by
    rw [(h₁ 0).2, (hz b (right_mem_Icc.2 hr.lt.le)).2, η₁.source, ← p.target, hp]; simp)
  have eb' : ζ₁ 1 = z' b' := hinj _ (h₁ 1).1 hzb' (by
    rw [(h₁ 1).2, (hz' b' (right_mem_Icc.2 hr'.lt.le)).2, η₁.target, ← p'.target, hp']; simp)
  set P : Path (z a) (z b) :=
    ⟨⟨fun u => z (a + u * (b - a)), hzc.comp_continuous (by fun_prop) (htime hr.lt.le)⟩,
      by simp, by simp⟩
  set P' : Path (z' a') (z' b') :=
    ⟨⟨fun u => z' (a' + u * (b' - a')), hzc'.comp_continuous (by fun_prop) (htime hr'.lt.le)⟩,
      by simp, by simp⟩
  set Q₀ : Path (z a) (z' a') := ⟨⟨ζ₀, hζ₀⟩, ea, ea'⟩
  set Q₁ : Path (z b) (z' b') := ⟨⟨ζ₁, hζ₁⟩, eb, eb'⟩
  have hside := fun k => stdTriangleSide_subset_truncatedTriangle k
  refine homotopic_of_convex_lift convex_truncatedTriangle
    ((T.face_continuousOn s.1).mono fun _ hw => hw.1)
    (fun _ hw => T.face_notMem_marked_of_truncated s.1 hw) (z := P.trans Q₁) (z' := Q₀.trans P')
    (P.trans Q₁).continuous (Q₀.trans P').continuous (fun u => ?_) (fun u => ?_) (fun u => ?_)
    (fun u => ?_) (by simp) (by simp)
  all_goals simp only [Path.trans_apply]
  all_goals split_ifs
  exacts [(hz _ (htime hr.lt.le _)).1, hside _ (h₁ _).1, hside _ (h₀ _).1,
    (hz' _ (htime hr'.lt.le _)).1, (hz _ (htime hr.lt.le _)).2.trans (hp _).symm, (h₁ _).2,
    (h₀ _).2, (hz' _ (htime hr'.lt.le _)).2.trans (hp' _).symm]

/-- A path is cut at a time into two paths that compose to it up to homotopy. -/
private lemma exists_split {γ : ℝ → S.carrier} {a b e : ℝ} (hb : b ∈ Ioo a e)
    {x y : S.punctured} {p : Path x y} (hp : ∀ u : I, (p u : S.carrier) = γ (a + u * (e - a))) :
    ∃ (m : S.punctured) (p₁ : Path x m) (p₂ : Path m y), (m : S.carrier) = γ b ∧
      (∀ u : I, (p₁ u : S.carrier) = γ (a + u * (b - a))) ∧
      (∀ u : I, (p₂ u : S.carrier) = γ (b + u * (e - b))) ∧ p.Homotopic (p₁.trans p₂) := by
  have hae : 0 < e - a := by linarith [hb.1, hb.2]
  set τ : I := ⟨(b - a) / (e - a), div_nonneg (by linarith [hb.1]) hae.le,
    (div_le_one hae).2 (by linarith [hb.2])⟩
  have hτ : (τ : ℝ) * (e - a) = b - a := div_mul_cancel₀ _ hae.ne'
  refine ⟨p τ, (p.subpath 0 τ).cast p.source.symm rfl, (p.subpath τ 1).cast rfl p.target.symm,
    ?_, fun u => ?_, fun u => ?_, ?_⟩
  · rw [hp, hτ, add_sub_cancel]
  · simp only [Path.cast_coe, Path.subpath, Path.coe_mk', ContinuousMap.coe_mk, comp_apply, hp]
    congr 1
    simp [Icc.convexComb, ← hτ]
    ring
  · simp only [Path.cast_coe, Path.subpath, Path.coe_mk', ContinuousMap.coe_mk, comp_apply, hp]
    congr 1
    simp only [Icc.convexComb, show ((1 : I) : ℝ) = 1 from rfl]
    linear_combination (1 - (u : ℝ)) * hτ
  · have h := (Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath p 0 τ 1⟩
      p.source.symm p.target.symm).symm
    have e : p = (p.subpath 0 1).cast p.source.symm p.target.symm := by ext u; simp
    have e' : ((p.subpath 0 τ).trans (p.subpath τ 1)).cast p.source.symm p.target.symm =
        ((p.subpath 0 τ).cast p.source.symm rfl).trans
          ((p.subpath τ 1).cast rfl p.target.symm) := Path.cast_trans _ _ _ _ _
    rw [← e, e'] at h
    exact h

variable {c c' : Fin T.numFaces × Fin 3 → ℕ} {e e' : ℝ} {t : Fin T.numFaces × Fin 3}
  {L : List (Fin T.numFaces × Fin 3)}

/-- **Paths through the faces across the same sides bound a square with any paths in the edges
they start and stop at.** -/
theorem CrossesAlong.homotopic (hc : T.CrossesAlong γ c a s L e t)
    (hγ : ContinuousOn γ (Icc a e)) (hc' : T.CrossesAlong γ' c' a' s L e' t)
    (hγ' : ContinuousOn γ' (Icc a' e')) {x y x' y' : S.punctured} {p : Path x y}
    {p' : Path x' y'} (hp : ∀ u : I, (p u : S.carrier) = γ (a + u * (e - a)))
    (hp' : ∀ u : I, (p' u : S.carrier) = γ' (a' + u * (e' - a')))
    {η₀ : Path x x'} {η₁ : Path y y'}
    (h₀ : ∀ u, (η₀ u : S.carrier) ∈ (T.edge (T.side s.1 s.2)).inner)
    (h₁ : ∀ u, (η₁ u : S.carrier) ∈ (T.edge (T.side t.1 t.2)).inner) :
    (p.trans η₁).Homotopic (η₀.trans p') := by
  induction hc generalizing a' x x' p p' η₀ with
  | last hr _ =>
    cases hc' with
    | last hr' _ => exact hr.homotopic hγ hr' hγ' hp hp' h₀ h₁
  | @cross a b e s h s₂ L t hr _ he hne hc ih =>
    cases hc' with
    | @cross _ b' _ _ _ s₂' _ _ hr' _ he' hne' hc' =>
      obtain rfl : s₂' = s₂ := T.gluing.eq_of_side_eq he' he hne' hne
      obtain ⟨m, p₁, p₂, hm, hp₁, hp₂, hsplit⟩ := exists_split ⟨hr.lt, hc.lt⟩ hp
      obtain ⟨m', p₁', p₂', hm', hp₁', hp₂', hsplit'⟩ := exists_split ⟨hr'.lt, hc'.lt⟩ hp'
      obtain ⟨ηm, hηm⟩ := (T.edge (T.side h.1 h.2)).exists_path_inner (x := m) (y := m')
        (hm ▸ hr.right_mem) (hm' ▸ hr'.right_mem)
      have hfirst := hr.homotopic (hγ.mono (Icc_subset_Icc_right hc.lt.le)) hr'
        (hγ'.mono (Icc_subset_Icc_right hc'.lt.le)) hp₁ hp₁' h₀ hηm
      have hrest := ih (hγ.mono (Icc_subset_Icc_left hr.lt.le)) hc'
        (hγ'.mono (Icc_subset_Icc_left hr'.lt.le)) hp₂ hp₂' (fun u => he.symm ▸ hηm u) h₁
      exact ((hsplit.hcomp (.refl η₁)).trans (Path.Homotopic.trans_assoc _ _ _)).trans
        ((((Path.Homotopic.refl p₁).hcomp hrest).trans
          (Path.Homotopic.trans_assoc _ _ _).symm).trans
          (((hfirst.hcomp (.refl p₂')).trans (Path.Homotopic.trans_assoc _ _ _)).trans
            ((Path.Homotopic.refl η₀).hcomp hsplit'.symm)))

end IdealTriangulation

end Canon

end
