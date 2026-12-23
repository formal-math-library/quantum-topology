/-
The relations at the wall hold for the values of the webs of the half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.CrossedPoints
import Canon.Lemmas.Skein.SLnCounit.WallArcStraightening
import Canon.Lemmas.Skein.SLnCounit.WallCapNearPart
import Canon.Lemmas.Skein.SLnCounit.WallCapPicture
import Canon.Lemmas.Skein.SLnCounit.WallEntries
import Canon.Lemmas.Skein.SLnCounit.WallInsertion
import Canon.Lemmas.Skein.SLnCounit.WallPictureAgreement
import Canon.Lemmas.Skein.SLnCounit.WallVertexInside

/-!
# The relations at the wall for the value of the half-plane

In a box at the wall the webs of a relation are a picture and straight strands, so the value of
the first is an entry of an insertion of the morphism of the picture; its entries are the
coefficients of the relation.

## Main results

* `Skein.SLnCounit.webVal_vertexNearWall`, `Skein.SLnCounit.webVal_capAtWall`,
  `Skein.SLnCounit.webVal_capNearWall`, `Skein.SLnCounit.webVal_crossingAtWall`: the relations.
* `Skein.SLnCounit.sum_webVal_eq_zero_of_mem_wallRelators`: all relators at the wall vanish.
-/

open CategoryTheory Set RibbonGraphB
open Skein.WebPicture (ModelVec strandPos wallStates wallPoint halfPoint vertexNearWall capAtWall
  capNearWall crossingAtWall twoAtWall)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein
open FramedWeb (arcConstant)

variable {R : Type u} [CommRing R] (v : Rˣ) {n : ℕ} {r ρ : ℝ}

/-- The ends of a picture are in the box. -/
theorem wallStates_subset {m : ℕ} (hρ : ρ ≤ 1) (hm : ∀ j : Fin m, |strandPos m j| ≤ ρ)
    (s : Fin m → Fin n) (q : Fin n) : wallStates s q ⊆ standardWallBox ρ := by
  rintro _ ⟨j, -, rfl⟩
  exact wallPoint_mem_standardWallBox (hm j) ((hm j).trans (by linarith))

/-- The ends of a picture in the cube. -/
theorem image_wallStates {g : ModelVec → ModelVec} (hg : ∀ z : ModelVec, z.1 0 = 0 → g z = z)
    {m : ℕ} (s : Fin m → Fin n) (q : Fin n) :
    (fun p => wallMap r (g (wallCoord p))) '' wallStates s q =
      {p | ∃ j, s j = q ∧ p = wallEnd r (strandPos m j)} := by
  have h : ∀ a, wallMap r (g (wallCoord (wallPoint a))) = wallEnd r a := fun a => by
    have h1 : wallCoord (wallPoint a) = ((!₂[(0 : ℝ), a] : EuclideanSpace ℝ (Fin 2)), a) :=
      Prod.ext (WebPicture.coe_halfPoint le_rfl a) rfl
    rw [h1, hg _ (by simp)]
    simp [wallMap, wallEnd]
  ext p
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, h _⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h _⟩

/-- Two webs which agree outside a box have the same states outside. -/
theorem image_states_diff {W W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {B : Set (ℝ × ℝ × ℝ)} (h : W.AgreeOutside (cubeCoord ⁻¹' B) W') (q : Fin n) :
    cubeCoord '' W.states q \ B = cubeCoord '' W'.states q \ B := by
  rw [← image_sdiff_preimage, ← image_sdiff_preimage, h.2.2 q]

/-- Two places of a row of two. -/
theorem two_places (i : Fin 2) :
    (![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] : Fin 2 → ℝ) i =
      1 / 2 + 5 / 12 * (![-1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
  fin_cases i <;> norm_num

/-- They are inside. -/
theorem two_places_mem (i : Fin 2) :
    (![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] : Fin 2 → ℝ) i ∈ Ioo (0 : ℝ) 1 := by
  fin_cases i <;> norm_num

/-- They increase. -/
theorem strictMono_two_places : StrictMono (![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] : Fin 2 → ℝ) :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num

/-- The heights of two ends increase. -/
theorem strictMono_two_heights : StrictMono (![-1 / 2, 1 / 2] : Fin 2 → ℝ) :=
  Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num

/-- They are small. -/
theorem abs_two_heights (i : Fin 2) : |(![-1 / 2, 1 / 2] : Fin 2 → ℝ) i| < 3 / 4 := by
  fin_cases i <;> norm_num [abs_lt]

/-- The heights of two strands at the wall are small. -/
theorem abs_strandPos_two (i : Fin 2) : |strandPos 2 i| ≤ 3 / 4 := by
  rw [strandPos_two]
  exact (abs_two_heights i).le

variable [NeZero n]

/-- **A vertex next to the wall.** -/
theorem webVal_vertexNearWall (hn : 2 ≤ n) {b : Bool}
    {W₀ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {W : Equiv.Perm (Fin n) → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.IsWallMove Skein.halfPlaneOrientation
      (fun i : Option (Equiv.Perm (Fin n)) => i.elim W₀ W)
      (fun i => i.elim (vertexNearWall n b) fun _ => WebPicture.wallStrands n b)
      (fun i => i.elim {(halfPoint 1 0, 0)} fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k))) :
    webVal v W₀ = ∑ σ : Equiv.Perm (Fin n),
      ((((v ^ (n.choose 2 * (2 * n + 1)))⁻¹ : Rˣ) : R) *
        (-((v ^ (2 * n) : Rˣ) : R)) ^ Garside.Perm.invCount σ) * webVal v (W σ) := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set ρ : ℝ := 1 - 1 / (2 * n) with hρdef
  have hinv : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith, sub_lt_self _ (one_div_pos.2 (by linarith))⟩
  have hsmall : ∀ i : Fin n, |strandPos n i| < ρ := fun i => abs_strandPos_lt le_rfl i
  have hk0 : (0 : ℝ) < n / (4 * (n + 1)) := div_pos (by linarith) (by linarith)
  have hk1 : (n : ℝ) / (4 * (n + 1)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  obtain ⟨C, φ, hφ, hmoved, hφ1⟩ := exists_legStraightening hk0 hk1
    (show (0 : ℝ) < 1 / (4 * n) from one_div_pos.2 (by linarith))
  have hbox : 1 / (4 * (n : ℝ)) ≤ ρ :=
    (one_div_le_one_div_of_le (by norm_num) (by linarith : (4 : ℝ) ≤ 4 * n)).trans (by linarith)
  have hfix : ∀ z : ModelVec, z.1 0 = 0 → φ 1 z = z := fun z hz => by
    by_contra hne
    linarith [(hmoved 1 z hne).1.1]
  have hpt : wallCoord ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) =
      ((!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) :=
    Prod.ext (WebPicture.coe_halfPoint zero_le_one 0) rfl
  have hV : ∀ i : Option (Equiv.Perm (Fin n)),
      i.elim {((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ)} (fun _ => ∅) ⊆
        standardWallBox ρ := by
    rintro (_ | σ) p hp
    · obtain rfl : p = (halfPoint 1 0, 0) := hp
      exact frontPoint_mem_standardWallBox hρ.1.le
    · exact hp.elim
  have hA := vertexNearWall_inter_outside n b fun i => (hsmall i).le
  obtain ⟨r, W', hr, hr', hiso, hag, hF, hVi, hTi, hfar⟩ := h.exists_box hρ.2.le
    (by rintro (_ | σ) (_ | τ) <;> first | rfl | exact hA | exact hA.symm) hV
    (by
      rintro (_ | σ) q
      · exact empty_subset _
      · exact wallStates_subset hρ.2.le (fun j => (hsmall j).le) _ q) hφ
    (fun s z hz => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmoved s z hz
      exact ⟨by linarith, by linarith, h3, h4.trans hbox⟩)
  -- the column
  obtain ⟨Z, hZ⟩ := exists_isColumnLevel hr
  have hplain := image_wallStrands hr le_rfl hρ.2.le (φ := φ 1)
    (fun z hz => ⟨(hmoved 1 z hz).1, (hmoved 1 z hz).2.2⟩) hφ1 b
  have hw : ∀ i : Fin n, 1 / 2 + 5 / 12 * strandPos n i ∈ Ioo (0 : ℝ) 1 := fun i => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (WebPicture.abs_strandPos_lt_one i)
    exact ⟨by linarith, by linarith⟩
  have hmono : StrictMono fun i : Fin n => 1 / 2 + 5 / 12 * strandPos n i := fun i j hij => by
    linarith [WebPicture.strandPos_lt hij]
  obtain ⟨kl, kr, L, U, B₁, C₁, G, M, P, hL, hU, hQ, hM, h0, h1⟩ :=
    exists_wall_insertion v hr hr' hρ hZ (W := ![W' none, W' (some 1)])
      (fun i j => by fin_cases i <;> fin_cases j <;> exact hag _ _)
      (a := Fin.elim0) (k := Fin.elim0) (w := Fin.elim0) (k' := fun _ => !b)
      (w' := fun i => 1 / 2 + 5 / 12 * strandPos n i) (fun i => i.elim0) hw (fun i => i.elim0)
      hmono (fun _ => rfl) (isBoxPicture_vertexNearWall (b := b) hφ1 hr hρ.1.le)
      (fun _ _ hij => WebPicture.strandPos_lt hij) hsmall (hF none) ((hF _).trans hplain)
      (V := {wallVertex r}) (by
        refine (hVi none).trans ((image_singleton).trans ?_)
        rw [hpt, (hφ1 _ (by simp) rfl).1]
        simp [wallMap, wallVertex])
      ((hVi _).trans (image_empty _))
      (s := Fin.elim0) (fun q => ((hTi none q).trans (image_empty _)).trans (by simp))
      (fun q => (hTi _ q).trans (image_wallStates hfix _ q))
      (fun i q => by fin_cases i <;> exact hfar _ q)
      (Q := fun P => ∀ w, entry P (List.ofFn w) [] = vertexOut v w)
      (fun {N γ D C η T} hD hS hη hη' hT => by
        obtain ⟨D₁, h₁, h₂, hplanar, hent⟩ :=
          exists_vertexPart (ρ := ρ) (v := v) b hr hr' hρ hZ hη hη' hφ1 hw hmono
        obtain ⟨P, hPf, hPe⟩ := exists_diagram_of_eq rfl endRow_elim0_eq_empty.symm isCentred_endRow
          isCentred_endRow Boundary.isCentred_empty isCentred_endRow D₁
        obtain ⟨δ, rv, hf⟩ := hS.fits
        obtain ⟨hin, hin₂⟩ := Fits.vertex_inside (b := b) hφ1 v hf hr hρ.1.le
          (by linarith [sq_nonneg η]) hD.framed_iff (fun x c hc hx => (hD.vertex x c hc hx).2)
          (by
            obtain ⟨c, hc⟩ := hD.exists_vertex _ rfl
            exact ⟨c, hc ▸ interior_subset (mem_interior_wallBox hr hρ (Or.inl rfl))⟩)
          (fun x c _ u hu => hS.piece x u hu) hS.square hT
        refine ⟨P, P, P, fun w => (hPe _ _).trans (hent w), rfl, by rw [hPf, hplanar], ?_, ?_⟩
        · rw [hPf, h₁, hin, iUnion_of_empty, union_empty]
        · rw [hPf, h₂, hin₂, image_singleton]
          rfl)
  refine (webVal_eq_of_isotopic v hn (hiso none)).trans ?_
  refine h0.trans ?_
  rw [List.ofFn_zero, List.nil_append, entry_comp_vertex hM strandCount_endRow strandCount_endRow hQ
    G [] hL hU]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  refine Eq.trans ?_ (webVal_eq_of_isotopic v hn (hiso (some σ))).symm
  obtain ⟨hf, hv⟩ := frames_eq_of_agreeOutside (hag (some σ) (some 1))
    ((hF (some σ)).trans (hF (some 1)).symm) ((hVi (some σ)).trans (hVi (some 1)).symm)
  exact (h1 _ _ hf hv (image_states_diff (hag _ none))
    fun q => (hTi _ q).trans (image_wallStates hfix _ q)).symm

/-- **A trivial arc at the wall.** -/
theorem webVal_capAtWall (hn : 2 ≤ n) {b : Bool} {i j : Fin n}
    {W : Fin 2 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.IsWallMove Skein.halfPlaneOrientation W ![capAtWall b, ∅] (fun _ => ∅)
      ![wallStates ![i, j], fun _ => ∅]) :
    webVal v (W 0) = (if i = Fin.rev j then (arcConstant n v i : R) else 0) * webVal v (W 1) := by
  obtain ⟨ε, C, φ, hε, hε', hφ, hmoved, -, hφ1⟩ :=
    exists_capStraightening (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
  have hρ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfix : ∀ z : ModelVec, z.1 0 = 0 → φ 1 z = z := fun z hz =>
    by_contra fun hne => (hmoved 1 z hne).1 hz
  have hA := capAtWall_inter_outside b (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)
  obtain ⟨r, W', hr, hr', hiso, hag, hF, hVi, hTi, hfar⟩ := h.exists_box (by norm_num)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, by simpa using hA⟩,
      Fin.forall_fin_two.2 ⟨by simpa using hA.symm, rfl⟩⟩)
    (fun _ => empty_subset _) (Fin.forall_fin_two.2
      ⟨wallStates_subset hρ.2.le abs_strandPos_two _, fun _ => empty_subset _⟩) hφ hmoved
  obtain ⟨Z, hZ⟩ := exists_isColumnLevel hr
  have hg := (hφ.contDiff_apply 1).differentiable (by simp)
  obtain ⟨kl, kr, L, U, B₁, C₁, G, M, P, hL, hU, hQ, hM, h0, h1⟩ :=
    exists_wall_insertion v hr hr' hρ hZ (W := W') hag
      (k := ![!b, b]) (a' := Fin.elim0) (k' := Fin.elim0) (w' := Fin.elim0)
      two_places_mem (fun i => i.elim0) strictMono_two_places (fun i => i.elim0) (fun i => i.elim0)
      (isBoxPicture_capAtWall b hr le_rfl hε hε' hg hφ1) (fun i => i.elim0) (fun i => i.elim0)
      (hF 0) ((hF 1).trans (by simp)) ((hVi 0).trans (image_empty _))
      ((hVi 1).trans (image_empty _))
      (s := ![i, j]) (fun q => (hTi 0 q).trans (by
        rw [← strandPos_two]
        exact image_wallStates hfix _ q))
      (s' := Fin.elim0) (fun q => ((hTi 1 q).trans (image_empty _)).trans (by simp)) hfar
      (Q := fun P => ∀ x y, entry P [] [x, y] = cupMat v PUnit.unit (x, y))
      (fun {N γ D C η T} hD hS _ _ hT => by
        obtain ⟨D₁, P₁, hfig, hplanar, hD₁, hP₁⟩ := exists_capAtWallPart (v := v) b hr hr' hρ le_rfl
          hZ hε hε' hg hφ1 two_places_mem strictMono_two_places
        obtain ⟨D₀, hD₀f, hD₀e⟩ := exists_diagram_of_eq endRow_elim0_eq_empty.symm rfl
          Boundary.isCentred_empty
          isCentred_endRow isCentred_endRow isCentred_endRow D₁
        obtain ⟨P, hPf, hPe⟩ := exists_diagram_of_eq endRow_elim0_eq_empty.symm rfl
          Boundary.isCentred_empty
          isCentred_endRow isCentred_endRow isCentred_endRow P₁
        obtain ⟨hin, hin₂⟩ := hD.inside_eq hS (mem_of_cubeFrames_box (hF 0)) hT
        refine ⟨P, P, D₀, fun x y => (hPe _ _).trans (hP₁ x y), hom_ext_entry fun l l' => ?_,
          by rw [hPf, hplanar], ?_, ?_⟩
        · by_cases hl : l = []
          · subst hl
            rw [hD₀e, hPe]
            by_cases hl' : l'.length = 2
            · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl'
              rw [hD₁, hP₁]
            · rw [entry_eq_zero_right _ _ (by rwa [strandCount_endRow]),
                entry_eq_zero_right _ _ (by rwa [strandCount_endRow])]
          · have hlen : l.length ≠ 0 := fun h0 => hl (List.length_eq_zero_iff.1 h0)
            exact (entry_eq_zero_left _ (fun h0 => hlen (h0.trans strandCount_endRow)) _).trans
              (entry_eq_zero_left _ (fun h0 => hlen (h0.trans strandCount_endRow)) _).symm
        · rw [hD₀f, hfig, hin]
          congr
          ext z
          simp [Fin.exists_fin_two]
        · rw [hD₀f, hfig, hin₂, image_empty, lowFigure_snd])
  rw [webVal_eq_of_isotopic v hn (hiso 0), webVal_eq_of_isotopic v hn (hiso 1)]
  refine h0.trans ?_
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  refine (entry_comp_cup hM strandCount_endRow strandCount_endRow hQ G [] hL hU i j).trans
    (congrArg _ ?_)
  refine ((h1 (W' 1) Fin.elim0 rfl rfl (image_states_diff (hag 1 0))
    fun q => ((hTi 1 q).trans (image_empty _)).trans (by simp)).trans ?_).symm
  simp

/-- **An arc turning back in front of the wall.** -/
theorem webVal_capNearWall (hn : 2 ≤ n) {b : Bool}
    {W₀ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {W : Fin n → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.IsWallMove Skein.halfPlaneOrientation
      (fun i : Option (Fin n) => i.elim W₀ W)
      (fun i => i.elim (capNearWall b) fun _ => twoAtWall (!b) b) (fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun k => wallStates ![k, Fin.rev k])) :
    webVal v W₀ = ∑ k : Fin n,
      (((arcConstant n v (Fin.rev k))⁻¹ : Rˣ) : R) * webVal v (W k) := by
  have hρ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hA := capNearWall_inter_outside b (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)
  obtain ⟨r, W', hr, hr', hiso, hag, hF, hVi, hTi, hfar⟩ := h.exists_box hρ.2.le
    (by rintro (_ | σ) (_ | τ) <;> first | rfl | exact hA | exact hA.symm)
    (fun _ => empty_subset _)
    (by
      rintro (_ | k) q
      · exact empty_subset _
      · exact wallStates_subset hρ.2.le abs_strandPos_two _ q)
    CompactFamily.isIsotopy_id fun s z hz => absurd rfl hz
  obtain ⟨Z, hZ⟩ := exists_isColumnLevel hr
  obtain ⟨kl, kr, L, U, B₁, C₁, G, M, P, hL, hU, hQ, hM, h0, h1⟩ :=
    exists_wall_insertion v hr hr' hρ hZ (W := ![W' none, W' (some 0)])
      (fun i j => by fin_cases i <;> fin_cases j <;> exact hag _ _)
      (a := Fin.elim0) (k := Fin.elim0) (w := Fin.elim0) (a' := ![-1 / 2, 1 / 2])
      (k' := ![b, !b]) (fun i => i.elim0) two_places_mem (fun i => i.elim0)
      strictMono_two_places two_places (isBoxPicture_capNearWall (b := b) hr)
      strictMono_two_heights abs_two_heights (hF none)
      (((hF (some 0)).trans (image_twoAtWall hr le_rfl hρ.2.le (!b) b)).trans (by simp))
      ((hVi none).trans (image_empty _)) ((hVi _).trans (image_empty _))
      (s := Fin.elim0) (fun q => ((hTi none q).trans (image_empty _)).trans (by simp))
      (fun q => (hTi _ q).trans (by
        rw [← strandPos_two]
        exact image_wallStates (fun _ _ => rfl) _ q))
      (fun i q => by fin_cases i <;> exact hfar _ q)
      (Q := fun P => ∀ x y, entry P [x, y] [] = capMat v (x, y) PUnit.unit)
      (fun {N γ D C η T} hD hS _ _ hT => by
        obtain ⟨D₁, hfig, hplanar, hent⟩ := exists_capNearPart (v := v) hr hr' hρ hZ two_places_mem
          strictMono_two_places b
        obtain ⟨P, hPf, hPe⟩ := exists_diagram_of_eq rfl endRow_elim0_eq_empty.symm isCentred_endRow
          isCentred_endRow Boundary.isCentred_empty isCentred_endRow D₁
        obtain ⟨hin, hin₂⟩ := hD.inside_eq hS (mem_of_cubeFrames_box (hF none)) hT
        refine ⟨P, P, P, fun x y => (hPe _ _).trans (hent x y), rfl, by rw [hPf, hplanar], ?_, ?_⟩
        · rw [hPf, hfig, hin, iUnion_of_empty, union_empty]
        · rw [hPf, hfig, hin₂, image_empty, lowFigure_snd])
  refine (webVal_eq_of_isotopic v hn (hiso none)).trans ?_
  refine h0.trans ?_
  rw [List.ofFn_zero, List.nil_append, entry_comp_cap hM strandCount_endRow strandCount_endRow hQ
    G [] hL hU]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  refine Eq.trans ?_ (webVal_eq_of_isotopic v hn (hiso (some k))).symm
  obtain ⟨hf, hv⟩ := frames_eq_of_agreeOutside (hag (some k) (some 0))
    ((hF (some k)).trans (hF (some 0)).symm) ((hVi (some k)).trans (hVi (some 0)).symm)
  refine ((h1 _ ![k, k.rev] hf hv (image_states_diff (hag _ none)) fun q => (hTi _ q).trans (by
    rw [← strandPos_two]
    exact image_wallStates (fun _ _ => rfl) _ q)).trans ?_).symm
  simp [List.ofFn_succ]

omit [NeZero n] in
/-- **The crossed strands in the column.** -/
theorem exists_crossingPart {Z : ℝ → ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hρ' : 3 / 4 ≤ ρ) (hZ : IsColumnLevel r Z) (k : Bool) :
    ∃ D P : Diagram
      (endRow (R := R) (n := n) v (fun _ => k) ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] two_places_mem
        strictMono_two_places)
      (endRow (R := R) (n := n) v (fun _ => k) ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] two_places_mem
        strictMono_two_places),
      (D.figure.map (squeeze false)).map (column r ρ Z) = lowFigure v (⋃ i,
        (strandSet r (![(-1 / 2 : ℝ), 1 / 2] i) (![(-1 / 2 : ℝ), 1 / 2] i.rev) k ∪
          collarSet r (![(-1 / 2 : ℝ), 1 / 2] i)
            (1 / 2 + ![(1 : ℝ) / 2 - 5 / 24, 1 / 2 + 5 / 24] i / 4) k)) ∧
      P.figure.map middleTop = (D.figure.map (squeeze true)).map (column r ρ Z) ∧
      ∀ p q i j : Fin n, entry (P.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow
        isCentred_endRow) [p, q] [i, j] = rPos v p q i j := by
  set a : Fin 2 → ℝ := ![-1 / 2, 1 / 2] with ha
  set w : Fin 2 → ℝ := ![1 / 2 - 5 / 24, 1 / 2 + 5 / 24] with hw
  have hd : IsWallData ρ (a ∘ Fin.rev) a (w ∘ Fin.rev) :=
    ⟨fun i => (abs_two_heights _).trans_le hρ',
      fun i => (abs_two_heights i).le.trans (by norm_num), fun i => two_places_mem _,
      strictMono_two_heights.injective.comp Fin.rev_injective,
      strictMono_two_heights.injective,
      strictMono_two_places.injective.comp Fin.rev_injective⟩
  set L := hd.lanes hr hr' hρ hZ with hLdef
  have h0 : ∀ i, L.pos i 0 = (1 / 2, w i) := fun i => by
    rw [hLdef, hd.lanes_zero, hw, ha, two_places]
  have h1 : ∀ i, L.pos i 1 = (1 / 2, w i.rev) := fun i => hd.lanes_one hr hr' hρ hZ i
  have hY : (endRow (R := R) (n := n) v (fun _ => k) w two_places_mem strictMono_two_places).pts =
      ((colouredPoints v L fun _ => k).boundary 1).pts := by
    refine Eq.trans (Fin.rev_surjective.range_comp
      fun i => (((1 : ℝ) / 2, w i), ((1 : ℝ), (0 : ℝ)), colour (R := R) v, k)).symm ?_
    exact congrArg range (funext fun i => by
      simp [colouredPoints, Lanes.points, Lanes.tracks, h1])
  obtain ⟨D, hD⟩ := (colouredPoints (R := R) (n := n) v L fun _ => k).exists_diagram _ _
    (boundary_colouredPoints v L _ h0) hY
  obtain ⟨L', P, hL', hP, hPmid⟩ := exists_shrunk hr hr' hZ L (fun _ => k)
    (boundary_colouredPoints v L _ h0) hY D hD
  refine ⟨D, P, ?_, hPmid, fun p q i j => ?_⟩
  · rw [hd.map_colouredPoints hr hr' hρ hZ (fun _ => k) D hD]
    congr 1
    refine Eq.trans ?_ (Fin.rev_surjective.iUnion_comp fun i => strandSet r (a i) (a i.rev) k ∪
      collarSet r (a i) (1 / 2 + w i / 4) k)
    simp only [Function.comp_apply, Fin.rev_rev]
  have hover : ∀ t, (L.pos 0 t).2 = (L.pos 1 t).2 → (L.pos 1 t).1 < (L.pos 0 t).1 := by
    intro t he
    have hne : (L.pos 0 t).1 ≠ (L.pos 1 t).1 := fun e =>
      absurd (L.pos_injective 0 1 t (Prod.ext e he)) (by decide)
    have hc := (columnWidth_mem hr hr' hρ (Z (t / 2))).1
    have hH := (wallHeight_mem r (Z (t / 2))).1
    simp only [hLdef, IsWallData.lanes, wallPos, Function.comp_apply, ha] at hne ⊢
    simp only [show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hne ⊢
    have hpos : 0 < wallHeight r (Z (t / 2)) := hH.lt_of_ne fun e => hne (by simp [← e])
    have := div_pos (mul_pos hr hpos) hc
    linarith [show r * (-1 / 2) * wallHeight r (Z (t / 2)) / columnWidth r ρ (Z (t / 2)) =
        -(1 / 2) * (r * wallHeight r (Z (t / 2)) / columnWidth r ρ (Z (t / 2))) by ring,
      show r * (1 / 2) * wallHeight r (Z (t / 2)) / columnWidth r ρ (Z (t / 2)) =
        1 / 2 * (r * wallHeight r (Z (t / 2)) / columnWidth r ρ (Z (t / 2))) by ring]
  refine entry_presentedVal_crossedPoints L' k (fun i => ?_) (fun i => ?_) (fun t he => ?_) hP
    p q i j
  · rw [hL', h0]
    simp
  · rw [hL', h1]
    simp
  · simp only [hL'] at he ⊢
    linarith [hover t he]

/-- **A crossing next to the wall.** -/
theorem webVal_crossingAtWall (hn : 2 ≤ n) {b : Bool} {i j : Fin n}
    {W : Fin 3 → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (h : FramedWeb.IsWallMove Skein.halfPlaneOrientation W
      ![crossingAtWall b, twoAtWall b b, twoAtWall b b] (fun _ => ∅)
      ![wallStates ![i, j], wallStates ![i, j], wallStates ![j, i]]) :
    webVal v (W 0) =
      (if j < i then (((v ^ 2)⁻¹ : Rˣ) : R) *
        (((v ^ (2 * n) : Rˣ) : R) - (((v ^ (2 * n))⁻¹ : Rˣ) : R)) else 0) * webVal v (W 1) +
      (if i = j then (((v ^ 2)⁻¹ * v ^ (2 * n) : Rˣ) : R) else (((v ^ 2)⁻¹ : Rˣ) : R)) *
        webVal v (W 2) := by
  have hρ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hA := crossingAtWall_inter_outside b (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num)
  obtain ⟨r, W', hr, hr', hiso, hag, hF, hVi, hTi, hfar⟩ := h.exists_box hρ.2.le
    (fun x y => by fin_cases x <;> fin_cases y <;> first | rfl | exact hA | exact hA.symm)
    (fun _ => empty_subset _)
    (fun x q => by fin_cases x <;> exact wallStates_subset hρ.2.le abs_strandPos_two _ q)
    CompactFamily.isIsotopy_id fun s z hz => absurd rfl hz
  obtain ⟨Z, hZ⟩ := exists_isColumnLevel hr
  have hplain : ∀ x, x = 1 ∨ x = 2 → {z ∈ cubeFrames (W' x) | z.1 ∈ wallBox r (3 / 4)} =
      ⋃ l, strandSet r (![(-1 / 2 : ℝ), 1 / 2] l) (![(-1 / 2 : ℝ), 1 / 2] l) (!b) := by
    rintro x (rfl | rfl)
    · refine ((hF 1).trans (image_twoAtWall hr le_rfl hρ.2.le b b)).trans ?_
      exact iUnion_congr fun l => by fin_cases l <;> rfl
    · refine ((hF 2).trans (image_twoAtWall hr le_rfl hρ.2.le b b)).trans ?_
      exact iUnion_congr fun l => by fin_cases l <;> rfl
  have hstates : ∀ (x : Fin 3) (s : Fin 2 → Fin n),
      (![wallStates ![i, j], wallStates ![i, j], wallStates ![j, i]] :
        Fin 3 → Fin n → Set (EuclideanHalfSpace 2 × ℝ)) x = wallStates s →
      ∀ q, cubeCoord '' (W' x).states q ∩ wallBox r (3 / 4) =
        {p | ∃ l, s l = q ∧ p = wallEnd r (![(-1 / 2 : ℝ), 1 / 2] l)} := fun x s hs q => by
    rw [hTi x q, hs, ← strandPos_two]
    exact image_wallStates (fun _ _ => rfl) s q
  have hcross := image_crossingAtWall hr le_rfl hρ.2.le b
  obtain ⟨kl, kr, L, U, B₁, C₁, G, M, P, hL, hU, hQ, hM, h0, h1⟩ :=
    exists_wall_insertion v hr hr' hρ hZ (W := ![W' 0, W' 1])
      (fun x y => by fin_cases x <;> fin_cases y <;> exact hag _ _)
      (k := fun _ => !b) (a' := ![-1 / 2, 1 / 2]) (k' := fun _ => !b)
      two_places_mem two_places_mem strictMono_two_places strictMono_two_places two_places
      (isBoxPicture_iUnion_strandSet (b := fun l => ![(-1 / 2 : ℝ), 1 / 2] (Fin.rev l))
        (k := fun _ => !b) hr strictMono_two_heights abs_two_heights)
      strictMono_two_heights abs_two_heights ((hF 0).trans hcross) (hplain 1 (Or.inl rfl))
      ((hVi 0).trans (image_empty _)) ((hVi 1).trans (image_empty _))
      (hstates 0 _ rfl) (hstates 1 _ rfl)
      (fun x q => by fin_cases x <;> exact hfar _ q)
      (Q := fun P => ∀ p q x y, entry P [p, q] [x, y] = rPos v p q x y)
      (fun {N γ D C η T} hD hS _ _ hT => by
        obtain ⟨D₀, P, hfig, hPmid, hent⟩ :=
          exists_crossingPart (n := n) v hr hr' hρ le_rfl hZ (!b)
        obtain ⟨hin, hin₂⟩ := hD.inside_eq hS (mem_of_cubeFrames_box ((hF 0).trans hcross)) hT
        refine ⟨P, D₀, D₀, hent, rfl, hPmid, ?_, ?_⟩
        · rw [hfig, hin, iUnion_union_distrib]
        · rw [hfig, hin₂, image_empty, lowFigure_snd])
  rw [webVal_eq_of_isotopic v hn (hiso 0), webVal_eq_of_isotopic v hn (hiso 1),
    webVal_eq_of_isotopic v hn (hiso 2)]
  refine h0.trans ?_
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  refine (entry_comp_crossing hM strandCount_endRow strandCount_endRow hQ G [] hL hU i j).trans ?_
  obtain ⟨hf, hv⟩ := frames_eq_of_agreeOutside (hag 2 1)
    ((hplain 2 (Or.inr rfl)).trans (hplain 1 (Or.inl rfl)).symm) ((hVi _).trans (hVi _).symm)
  rw [h1 (W' 1) _ rfl rfl (image_states_diff (hag 1 0)) (hstates 1 _ rfl),
    h1 (W' 2) _ hf hv (image_states_diff (hag 2 0)) (hstates 2 _ rfl)]
  simp [List.ofFn_succ]

/-- **The relators at the wall of the half-plane vanish on the values of the webs.** -/
theorem sum_webVal_eq_zero_of_mem_wallRelators (hn : 2 ≤ n)
    {c : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n →₀ R}
    (hc : c ∈ FramedWeb.wallRelators n halfPlaneOrientation v) :
    (c.sum fun W r => r * webVal v W) = 0 := by
  have e : (c.sum fun W r => r * webVal v W) = Finsupp.linearCombination R (webVal v) c := rfl
  rw [e]
  rcases hc with ((⟨b, W₀, W, hm, rfl⟩ | ⟨b, i, j, W, hm, rfl⟩) | ⟨b, W₀, W, hm, rfl⟩) |
      ⟨b, i, j, W, hm, rfl⟩
  · simp only [map_sub, map_sum, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    rw [webVal_vertexNearWall v hn hm, sub_self]
  · simp only [map_sub, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    rw [webVal_capAtWall v hn hm, sub_self]
  · simp only [map_sub, map_sum, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    rw [webVal_capNearWall v hn hm, sub_self]
  · simp only [map_sub, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
    rw [webVal_crossingAtWall v hn hm]
    ring

end Skein.SLnCounit

end
