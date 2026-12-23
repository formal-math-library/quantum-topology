/-
The action of the skeins of a two-sided collar on the skein modules of the two sides.
-/
import Canon.Lemmas.Manifold.BicollarMap
import Canon.Lemmas.WRT.CollarReparam
import Canon.Lemmas.Skein.BandFamilyUnion
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.HeightOrientation

/-!
# Skeins of a two-sided collar acting on the two sides

Let `B : S × ℝ → N` be a two-sided collar of a closed surface `S` in a manifold `N` without
boundary: an injective local diffeomorphism.  Let `U₁` and `U₂` be disjoint open subsets of `N`
such that `B (x, t)` lies in `U₁` exactly for `t < 0` and in `U₂` exactly for `t > 0`.  The
collar `i (x, t) = B (x, lowerCollar t)` of the end of `U₁` lets framed links of `S × ℝ` act on
framed links of `U₁`: push the link of `U₁` away from the end and add the link of the collar.

This file proves, by explicit deformations of bands along the collar direction, that this
action is a well defined bilinear map of skein modules, that it is unital and compatible with
stacking, and that it has an adjoint for the pairing of the skein modules of `U₁` and `U₂` in
the skein module of `N`.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein

noncomputable section

namespace WRT

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-! ### Moving pieces along a two-sided collar -/

section Pieces

variable [BoundarylessManifold I N] {B : S × ℝ → N}

/-- A family of reparametrised copies of the collar is a moving piece. -/
theorem isMovingPiece_bicollar (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B)
    (hinj : Injective B) {κ : ℝ → ℝ → ℝ} (hκ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => κ p.1 p.2))
    (hr : ∀ u, IsReparam (κ u)) (A : Set (S × ℝ)) :
    IsMovingPiece I (J.prod 𝓘(ℝ, ℝ)) (fun (u : ℝ) (q : S × ℝ) => B (q.1, κ u q.2)) A :=
  ⟨Manifold.contMDiff_bicollar_family hB.contMDiff hκ,
    fun u _ => (Manifold.injective_bicollar_comp hinj (hr u).strictMono.injective).injOn,
    fun u _ q _ => Manifold.injective_mfderiv_bicollar_comp hB (hr u).differentiable
      (fun t => ((hr u).2 t).ne') q,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩

variable [T2Space N] [CompactSpace S]

/-- A family of maps moving the points of an open subset along the collar is a moving piece. -/
theorem isMovingPiece_bicollarMap (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B)
    (hinj : Injective B) {ψ : ℝ → ℝ → ℝ} (hψ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 p.2))
    (hr : ∀ u, IsReparam (ψ u)) {a : ℝ} (ha : ∀ u t, a ≤ |t| → ψ u t = t)
    (U : TopologicalSpace.Opens N) (A : Set U) :
    IsMovingPiece I I (fun (u : ℝ) (x : U) => Manifold.bicollarMap B (ψ u) (x : N)) A := by
  have hsm := Manifold.contMDiff_bicollarMap_family hB hinj hψ ha
  have hval : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × U => (p.1, (p.2 : N))) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  refine ⟨hsm.comp hval, fun u _ => ?_, fun u _ x _ => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · exact ((Manifold.injective_bicollarMap hinj (hr u).strictMono.injective).comp
      Subtype.val_injective).injOn
  · have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h1 : MDifferentiableAt I I (Manifold.bicollarMap B (ψ u)) (x : N) :=
      (Manifold.contMDiff_bicollarMap hB hinj (hr u).1 (ha u) (x : N)).mdifferentiableAt hn
    have h2 : MDifferentiableAt I I (Subtype.val : U → N) x :=
      contMDiff_subtype_val.mdifferentiableAt hn
    have h3 : mfderiv I I (fun x : U => Manifold.bicollarMap B (ψ u) (x : N)) x =
        (mfderiv I I (Manifold.bicollarMap B (ψ u)) (x : N)).comp
          (mfderiv I I (Subtype.val : U → N) x) := mfderiv_comp x h1 h2
    rw [h3, Manifold.mfderiv_opens_subtype_val]
    exact Manifold.injective_mfderiv_bicollarMap hB hinj (hr u).1
      (fun t => ((hr u).2 t).ne') (ha u) (x : N)

end Pieces

/-! ### Disjointness from heights -/

section Disjoint

variable {B : S × ℝ → N}

omit [TopologicalSpace S] [TopologicalSpace N] in
/-- Two reparametrised copies of the collar whose heights are separated are disjoint. -/
theorem disjoint_bicollar_image (hinj : Injective B) {κ κ' : ℝ → ℝ} {θ : ℝ}
    (hκ : ∀ t, κ t < θ) (hκ' : ∀ t, θ ≤ κ' t) (A A' : Set (S × ℝ)) :
    Disjoint ((fun q : S × ℝ => B (q.1, κ q.2)) '' A)
      ((fun q : S × ℝ => B (q.1, κ' q.2)) '' A') := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, -, rfl⟩ ⟨q', -, h⟩
  exact Manifold.bicollar_comp_ne hinj hκ hκ' q q' h.symm

omit [TopologicalSpace S] in
/-- A reparametrised copy of the collar above the height `θ` is disjoint from the image of a
subset of an open set moved to heights at most `θ`. -/
theorem disjoint_bicollar_bicollarMap_of_lt (hinj : Injective B) {κ ψ : ℝ → ℝ} {θ : ℝ}
    {U : TopologicalSpace.Opens N} {L' : Set U} (hκ : ∀ t, θ < κ t)
    (hψ : ∀ p t, B (p, t) ∈ Subtype.val '' L' → ψ t ≤ θ) (A : Set (S × ℝ)) :
    Disjoint ((fun q : S × ℝ => B (q.1, κ q.2)) '' A)
      ((fun x : U => Manifold.bicollarMap B ψ (x : N)) '' L') := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, -, rfl⟩ ⟨x, hx, h⟩
  exact Manifold.bicollar_comp_ne_bicollarMap_of_lt hinj hκ hψ q (mem_image_of_mem _ hx) h.symm

omit [TopologicalSpace S] in
/-- A reparametrised copy of the collar below the height `θ` is disjoint from the image of a
subset of an open set moved to heights at least `θ`. -/
theorem disjoint_bicollar_bicollarMap_of_gt (hinj : Injective B) {κ ψ : ℝ → ℝ} {θ : ℝ}
    {U : TopologicalSpace.Opens N} {L' : Set U} (hκ : ∀ t, κ t < θ)
    (hψ : ∀ p t, B (p, t) ∈ Subtype.val '' L' → θ ≤ ψ t) (A : Set (S × ℝ)) :
    Disjoint ((fun q : S × ℝ => B (q.1, κ q.2)) '' A)
      ((fun x : U => Manifold.bicollarMap B ψ (x : N)) '' L') := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, -, rfl⟩ ⟨x, hx, h⟩
  exact Manifold.bicollar_comp_ne_bicollarMap_of_gt hinj hκ hψ q (mem_image_of_mem _ hx) h.symm

omit [TopologicalSpace S] in
/-- The images of subsets of two disjoint open sets, moved to heights below and above `θ`,
are disjoint. -/
theorem disjoint_bicollarMap_bicollarMap (hinj : Injective B) {ψ ψ' : ℝ → ℝ} {θ : ℝ}
    {U U' : TopologicalSpace.Opens N} (hUU' : Disjoint (U : Set N) (U' : Set N)) {L : Set U}
    {L' : Set U'} (hψ : ∀ p t, B (p, t) ∈ Subtype.val '' L → ψ t < θ)
    (hψ' : ∀ p t, B (p, t) ∈ Subtype.val '' L' → θ ≤ ψ' t) :
    Disjoint ((fun x : U => Manifold.bicollarMap B ψ (x : N)) '' L)
      ((fun x : U' => Manifold.bicollarMap B ψ' (x : N)) '' L') := by
  have hd : Disjoint (Subtype.val '' L) (Subtype.val '' L') :=
    hUU'.mono (by rintro _ ⟨x, -, rfl⟩; exact x.2) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
  exact Manifold.bicollarMap_ne_bicollarMap hinj hd hψ hψ' (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hx') h.symm

end Disjoint

/-! ### Orientation -/

section Orientation

variable [FiniteDimensional ℝ F] [IsManifold J ∞ S] [IsManifold I ∞ N]
  {oS : Manifold.Orientation J S} {oR : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))}
  {oN : Manifold.Orientation I N} {B : S × ℝ → N}

/-- A reparametrised copy of an orientation-preserving collar preserves orientation. -/
theorem preserves_bicollar_comp (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B)
    (hBo : (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves oN B) {κ : ℝ → ℝ}
    (hκ : IsReparam κ) :
    (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves oN
      (fun q : S × ℝ => B (q.1, κ q.2)) := by
  intro q
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := Skein.Height.preserves_prodMap_id oS oR hκ.differentiable hκ.2 q
  have h2 := hBo (Prod.map id κ q)
  have h3 : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) κ) q :=
    mdifferentiableAt_id.prodMap' (hκ.differentiable q.2).mdifferentiableAt
  exact h2.comp h1 (hB.contMDiff.mdifferentiableAt hn) h3

variable [T2Space N] [CompactSpace S]

/-- Moving the points of the manifold along an orientation-preserving two-sided collar by a
reparametrisation which is the identity outside a compact interval preserves orientation. -/
theorem preserves_bicollarMap (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B)
    (hinj : Injective B)
    (hBo : (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves oN B) {ψ : ℝ → ℝ}
    (hψ : IsReparam ψ) {a : ℝ} (ha : ∀ t, a ≤ |t| → ψ t = t) :
    oN.Preserves oN (Manifold.bicollarMap B ψ) := by
  intro w
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  by_cases hw : w ∈ B '' (univ ×ˢ Icc (-a) a)
  · obtain ⟨q, -, rfl⟩ := hw
    have h1 := hBo q
    have h2 : (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).PreservesAt oN
        (Manifold.bicollarMap B ψ ∘ B) q := by
      rw [Manifold.bicollarMap_comp hinj]
      exact preserves_bicollar_comp hB hBo hψ q
    exact h1.of_comp_right h2
      ((Manifold.contMDiff_bicollarMap hB hinj hψ.1 ha (B q)).mdifferentiableAt hn)
      (hB.contMDiff.mdifferentiableAt hn)
  · have hopen : IsOpen (B '' (univ ×ˢ Icc (-a) a))ᶜ :=
      (Manifold.isClosed_image_bicollar hB.contMDiff.continuous a).isOpen_compl
    have heq : (id : N → N) =ᶠ[𝓝 w] Manifold.bicollarMap B ψ := by
      filter_upwards [hopen.mem_nhds hw] with w' hw'
      exact (Manifold.bicollarMap_of_notMem_image hinj ha hw').symm
    exact (oN.preservesAt_id w).congr_of_eventuallyEq heq

end Orientation

/-! ### Maps into an open subset -/

section Opens

variable [IsManifold I ∞ N] {oN : Manifold.Orientation I N}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {o : Manifold.Orientation I' M} {U : TopologicalSpace.Opens N}
  {oU : Manifold.Orientation I U}

omit [IsManifold I ∞ N] [IsManifold I' ∞ M] in
/-- A map into an open subset is smooth when it is smooth as a map into the manifold. -/
theorem contMDiff_of_coe_eq {f : M → U} {g : M → N} (hfg : ∀ x, (f x : N) = g x)
    (hg : ContMDiff I' I ∞ g) : ContMDiff I' I ∞ f := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have : Subtype.val ∘ f = g := funext hfg
  rw [this]
  exact hg

omit [TopologicalSpace M] in
/-- A map into an open subset is injective when it is injective as a map into the manifold. -/
theorem injective_of_coe_eq {f : M → U} {g : M → N} (hfg : ∀ x, (f x : N) = g x)
    (hg : Injective g) : Injective f := fun x y hxy =>
  hg (by rw [← hfg x, ← hfg y, hxy])

/-- A smooth map into an open subset preserves orientation when it does so as a map into the
manifold, the open subset carrying an orientation preserved by the inclusion. -/
theorem preserves_of_coe_eq (hU : oU.Preserves oN (Subtype.val : U → N)) {f : M → U} {g : M → N}
    (hfg : ∀ x, (f x : N) = g x) (hg : ContMDiff I' I ∞ g) (ho : o.Preserves oN g) :
    o.Preserves oU f := by
  intro x
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hgf : (Subtype.val : U → N) ∘ f = g := funext hfg
  exact Manifold.Orientation.PreservesAt.of_comp_left (hU (f x)) (hgf ▸ ho x)
    (contMDiff_subtype_val.mdifferentiableAt hn)
    ((contMDiff_of_coe_eq hfg hg).mdifferentiableAt hn)

end Opens

/-! ### Two-sided collars separating two open subsets -/

/-- The height change `t ↦ exp t` onto the positive heights is a reparametrisation. -/
theorem isReparam_up : IsReparam Skein.Height.up :=
  ⟨Skein.Height.contDiff_up, Skein.Height.deriv_up_pos⟩

/-- The height change `t ↦ -exp (-t)` onto the negative heights is a reparametrisation. -/
theorem isReparam_down : IsReparam Skein.Height.down :=
  ⟨Skein.Height.contDiff_down, Skein.Height.deriv_down_pos⟩

section Splitting

variable [FiniteDimensional ℝ F] [IsManifold J ∞ S] [IsManifold I ∞ N]

/-- A two-sided collar `B : S × ℝ → N` separating two open subsets: `B` is an injective local
diffeomorphism preserving orientation, the open subsets `U₁` and `U₂` are disjoint, and the point
`B (x, t)` lies in `U₁` exactly when `t < 0` and in `U₂` exactly when `0 < t`. -/
structure IsSplittingCollar (oS : Manifold.Orientation J S)
    (oR : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))) (oN : Manifold.Orientation I N)
    (B : S × ℝ → N) (U₁ U₂ : TopologicalSpace.Opens N) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B
  injective : Injective B
  preserves : (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves oN B
  mem_left_iff : ∀ p t, B (p, t) ∈ U₁ ↔ t < 0
  mem_right_iff : ∀ p t, B (p, t) ∈ U₂ ↔ 0 < t
  disjoint : Disjoint (U₁ : Set N) (U₂ : Set N)

variable {oS : Manifold.Orientation J S} {oR : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))}
  {oN : Manifold.Orientation I N} {B : S × ℝ → N} {U₁ U₂ : TopologicalSpace.Opens N}

namespace IsSplittingCollar

/-- A map moving the collar points along the collar keeps the lower side, when it keeps negative
heights negative. -/
theorem bicollarMap_mem_left (h : IsSplittingCollar oS oR oN B U₁ U₂) {ψ : ℝ → ℝ}
    (hψ : ∀ t, t < 0 → ψ t < 0) {x : N} (hx : x ∈ U₁) : Manifold.bicollarMap B ψ x ∈ U₁ := by
  by_cases hr : x ∈ range B
  · obtain ⟨⟨p, t⟩, rfl⟩ := hr
    rw [Manifold.bicollarMap_apply h.injective]
    exact (h.mem_left_iff _ _).2 (hψ t ((h.mem_left_iff p t).1 hx))
  · rw [Manifold.bicollarMap_of_notMem_range hr]
    exact hx

/-- A map moving the collar points along the collar keeps the upper side, when it keeps positive
heights positive. -/
theorem bicollarMap_mem_right (h : IsSplittingCollar oS oR oN B U₁ U₂) {ψ : ℝ → ℝ}
    (hψ : ∀ t, 0 < t → 0 < ψ t) {x : N} (hx : x ∈ U₂) : Manifold.bicollarMap B ψ x ∈ U₂ := by
  by_cases hr : x ∈ range B
  · obtain ⟨⟨p, t⟩, rfl⟩ := hr
    rw [Manifold.bicollarMap_apply h.injective]
    exact (h.mem_right_iff _ _).2 (hψ t ((h.mem_right_iff p t).1 hx))
  · rw [Manifold.bicollarMap_of_notMem_range hr]
    exact hx

/-- The collar points of a subset of the lower side have negative height. -/
theorem neg_of_mem_left (h : IsSplittingCollar oS oR oN B U₁ U₂) {L' : Set U₁} {p : S} {t : ℝ}
    (hm : B (p, t) ∈ Subtype.val '' L') : t < 0 := by
  obtain ⟨x, -, hx⟩ := hm
  exact (h.mem_left_iff p t).1 (hx ▸ x.2)

/-- The collar points of a subset of the upper side have positive height. -/
theorem pos_of_mem_right (h : IsSplittingCollar oS oR oN B U₁ U₂) {L' : Set U₂} {p : S} {t : ℝ}
    (hm : B (p, t) ∈ Subtype.val '' L') : 0 < t := by
  obtain ⟨x, -, hx⟩ := hm
  exact (h.mem_right_iff p t).1 (hx ▸ x.2)

/-- The collar points of a subset of the lower side which does not meet the collar
`(x, t) ↦ B (x, lowerCollar t)` of its end have height at most `-1`. -/
theorem le_neg_one_of_disjoint (h : IsSplittingCollar oS oR oN B U₁ U₂) {i : S × ℝ → U₁}
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2)) {L' : Set U₁}
    (hoff : Disjoint (range i) L') {p : S} {t : ℝ} (hm : B (p, t) ∈ Subtype.val '' L') :
    t ≤ -1 := by
  have ht0 : t < 0 := h.neg_of_mem_left hm
  obtain ⟨x, hx, hxe⟩ := hm
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨s, hs⟩ := exists_lowerCollar_eq hlt ht0
  have hix : i (p, s) = x := Subtype.ext (by rw [hi, hxe, hs])
  exact Set.disjoint_left.1 hoff ⟨(p, s), hix⟩ hx

variable [T2Space N] [CompactSpace S] [BoundarylessManifold I N]

/-- Every framed link of the lower side is isotopic to its image pushed away from the end. -/
theorem bandIsotopic_pushDown (h : IsSplittingCollar oS oR oN B U₁ U₂) {L' K : FramedLink I U₁}
    (hK : Subtype.val '' (K : Set U₁) =
      Manifold.bicollarMap B pushDown '' (Subtype.val '' (L' : Set U₁))) :
    L'.BandIsotopic K := by
  have hψ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => interp id pushDown p.1 p.2) :=
    contDiff_interp contDiff_id isReparam_pushDown.1
  have hr : ∀ u, IsReparam (interp id pushDown u) := fun u =>
    isReparam_id.interp isReparam_pushDown u
  have ha : ∀ u t, 6 ≤ |t| → interp id pushDown u t = t := fun u t ht =>
    interp_eq_of_eq rfl (pushDown_of_six_le_abs ht) u
  obtain ⟨n, G, hG, hset, hmem⟩ := FramedLink.exists_isBandDeformation_single
    (isMovingPiece_bicollarMap h.isLocalDiffeomorph h.injective hψ hr ha U₁ (L' : Set U₁))
  refine hG.bandIsotopic_opens (fun u i p => ?_) ?_ ?_
  · obtain ⟨x, hx⟩ := hmem u i p
    rw [← hx]
    exact h.bicollarMap_mem_left
      (fun t ht => interp_lt_of_lt ht ((pushDown_le_self t).trans_lt ht) u) x.2
  · rw [hset, interp_zero, Manifold.bicollarMap_id h.injective]
    rfl
  · rw [hset, interp_one, hK, Set.image_image]

/-- The union of a link of the collar with a link of the lower side off the collar is isotopic to
the union of the link of the collar with the link of the lower side pushed away from the end. -/
theorem bandIsotopic_collar_union (h : IsSplittingCollar oS oR oN B U₁ U₂)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {L' K K' : FramedLink I U₁}
    (hoff : ∀ p t, B (p, t) ∈ Subtype.val '' (L' : Set U₁) → t ≤ -1)
    (hK : Subtype.val '' (K : Set U₁) =
      (fun q : S × ℝ => B (q.1, lowerCollar q.2)) '' (L : Set (S × ℝ)) ∪
        Subtype.val '' (L' : Set U₁))
    (hK' : Subtype.val '' (K' : Set U₁) =
      (fun q : S × ℝ => B (q.1, lowerCollar q.2)) '' (L : Set (S × ℝ)) ∪
        Manifold.bicollarMap B pushDown '' (Subtype.val '' (L' : Set U₁))) :
    K.BandIsotopic K' := by
  have hκ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => lowerCollar p.2) :=
    isReparam_lowerCollar.1.comp contDiff_snd
  have hψ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => interp id pushDown p.1 p.2) :=
    contDiff_interp contDiff_id isReparam_pushDown.1
  have hr : ∀ u, IsReparam (interp id pushDown u) := fun u =>
    isReparam_id.interp isReparam_pushDown u
  have ha : ∀ u t, 6 ≤ |t| → interp id pushDown u t = t := fun u t ht =>
    interp_eq_of_eq rfl (pushDown_of_six_le_abs ht) u
  obtain ⟨n, G, hG, hset, hmem⟩ := FramedLink.exists_isBandDeformation_pair
    (isMovingPiece_bicollar (κ := fun _ => lowerCollar) h.isLocalDiffeomorph h.injective hκ
      (fun _ => isReparam_lowerCollar) (L : Set (S × ℝ)))
    (isMovingPiece_bicollarMap h.isLocalDiffeomorph h.injective hψ hr ha U₁ (L' : Set U₁))
    (fun u _ => disjoint_bicollar_bicollarMap_of_lt h.injective (θ := -1) neg_one_lt_lowerCollar
      (fun p t hm => interp_le_of_le (hoff p t hm) ((pushDown_le_self t).trans (hoff p t hm)) u)
      _)
  refine hG.bandIsotopic_opens (fun u i p => ?_) ?_ ?_
  · rcases hmem u i p with ⟨q, hq⟩ | ⟨x, hx⟩
    · rw [← hq]
      exact (h.mem_left_iff _ _).2 (lowerCollar_neg _)
    · rw [← hx]
      exact h.bicollarMap_mem_left
        (fun t ht => interp_lt_of_lt ht ((pushDown_le_self t).trans_lt ht) u) x.2
  · rw [hset, hK, interp_zero, Manifold.bicollarMap_id h.injective]
    rfl
  · rw [hset, hK', interp_one, Set.image_image]

/-- Associativity of the collar action, as an isotopy: the union of the stack of two links of the
collar with a link of the lower side off the collar is isotopic to the union of the first link
of the collar with the pushed union of the second link and the link of the lower side. -/
theorem bandIsotopic_assoc (h : IsSplittingCollar oS oR oN B U₁ U₂)
    {Lx Ly : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {L' K K' : FramedLink I U₁}
    (hoff : ∀ p t, B (p, t) ∈ Subtype.val '' (L' : Set U₁) → t ≤ -1)
    (hK : Subtype.val '' (K : Set U₁) =
      (fun q : S × ℝ => B (q.1, lowerCollar (Skein.Height.up q.2))) '' (Lx : Set (S × ℝ)) ∪
        (fun q : S × ℝ => B (q.1, lowerCollar (Skein.Height.down q.2))) '' (Ly : Set (S × ℝ)) ∪
          Subtype.val '' (L' : Set U₁))
    (hK' : Subtype.val '' (K' : Set U₁) =
      (fun q : S × ℝ => B (q.1, lowerCollar q.2)) '' (Lx : Set (S × ℝ)) ∪
        (fun q : S × ℝ => B (q.1, pushDown (lowerCollar q.2))) '' (Ly : Set (S × ℝ)) ∪
          Manifold.bicollarMap B pushDown '' (Subtype.val '' (L' : Set U₁))) :
    K.BandIsotopic K' := by
  -- the three families of reparametrisations
  have hx0 : IsReparam (lowerCollar ∘ Skein.Height.up) := isReparam_lowerCollar.comp isReparam_up
  have hy0 : IsReparam (lowerCollar ∘ Skein.Height.down) :=
    isReparam_lowerCollar.comp isReparam_down
  have hy1 : IsReparam (pushDown ∘ lowerCollar) := isReparam_pushDown.comp isReparam_lowerCollar
  have hκx : ContDiff ℝ ∞
      (fun p : ℝ × ℝ => interp (lowerCollar ∘ Skein.Height.up) lowerCollar p.1 p.2) :=
    contDiff_interp hx0.1 isReparam_lowerCollar.1
  have hκy : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      interp (lowerCollar ∘ Skein.Height.down) (pushDown ∘ lowerCollar) p.1 p.2) :=
    contDiff_interp hy0.1 hy1.1
  have hψ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => interp id pushDown p.1 p.2) :=
    contDiff_interp contDiff_id isReparam_pushDown.1
  have hr : ∀ u, IsReparam (interp id pushDown u) := fun u =>
    isReparam_id.interp isReparam_pushDown u
  have ha : ∀ u t, 6 ≤ |t| → interp id pushDown u t = t := fun u t ht =>
    interp_eq_of_eq rfl (pushDown_of_six_le_abs ht) u
  -- heights
  have hxlow : ∀ t, -1 / 2 < lowerCollar (Skein.Height.up t) := fun t =>
    neg_half_lt_lowerCollar (Skein.Height.up_pos t)
  have hylow : ∀ t, lowerCollar (Skein.Height.down t) < -1 / 2 := fun t =>
    lowerCollar_lt_neg_half (Skein.Height.down_neg t)
  have hy1low : ∀ t, pushDown (lowerCollar t) < -1 := fun t =>
    pushDown_lt_neg_one (lowerCollar_neg t)
  have hy1up : ∀ t, pushDown (-1) < pushDown (lowerCollar t) := fun t =>
    isReparam_pushDown.strictMono (neg_one_lt_lowerCollar t)
  obtain ⟨n, G, hG, hset, hmem⟩ := FramedLink.exists_isBandDeformation_triple
    (isMovingPiece_bicollar h.isLocalDiffeomorph h.injective hκx
      (fun u => hx0.interp isReparam_lowerCollar u) (Lx : Set (S × ℝ)))
    (isMovingPiece_bicollar h.isLocalDiffeomorph h.injective hκy
      (fun u => hy0.interp hy1 u) (Ly : Set (S × ℝ)))
    (isMovingPiece_bicollarMap h.isLocalDiffeomorph h.injective hψ hr ha U₁ (L' : Set U₁))
    (fun u _ => (disjoint_bicollar_image h.injective
      (κ := interp (lowerCollar ∘ Skein.Height.down) (pushDown ∘ lowerCollar) u)
      (κ' := interp (lowerCollar ∘ Skein.Height.up) lowerCollar u)
      (θ := (1 - Real.smoothTransition u) * (-1 / 2) + Real.smoothTransition u * (-1))
      (fun t => interp_lt (ψ₀ := lowerCollar ∘ Skein.Height.down) (ψ₁ := pushDown ∘ lowerCollar)
        (hylow t) (hy1low t) u)
      (fun t => (lt_interp (ψ₀ := lowerCollar ∘ Skein.Height.up) (ψ₁ := lowerCollar)
        (hxlow t) (neg_one_lt_lowerCollar t) u).le) _ _).symm)
    (fun u _ => disjoint_bicollar_bicollarMap_of_lt h.injective
      (κ := interp (lowerCollar ∘ Skein.Height.up) lowerCollar u) (ψ := interp id pushDown u)
      (θ := -1)
      (fun t => lt_interp_of_lt (ψ₀ := lowerCollar ∘ Skein.Height.up) (ψ₁ := lowerCollar)
        ((by norm_num : (-1 : ℝ) < -1 / 2).trans (hxlow t)) (neg_one_lt_lowerCollar t) u)
      (fun p t hm => interp_le_of_le (hoff p t hm) ((pushDown_le_self t).trans (hoff p t hm)) u)
      _)
    (fun u _ => disjoint_bicollar_bicollarMap_of_lt h.injective
      (κ := interp (lowerCollar ∘ Skein.Height.down) (pushDown ∘ lowerCollar) u)
      (ψ := interp id pushDown u)
      (θ := (1 - Real.smoothTransition u) * (-1) + Real.smoothTransition u * pushDown (-1))
      (fun t => lt_interp (ψ₀ := lowerCollar ∘ Skein.Height.down) (ψ₁ := pushDown ∘ lowerCollar)
        (neg_one_lt_lowerCollar _) (hy1up t) u)
      (fun p t hm => interp_le (hoff p t hm)
        (isReparam_pushDown.strictMono.monotone (hoff p t hm)) u) _)
  refine hG.bandIsotopic_opens (fun u i p => ?_) ?_ ?_
  · rcases hmem u i p with (⟨q, hq⟩ | ⟨q, hq⟩) | ⟨x, hx⟩
    · rw [← hq]
      exact (h.mem_left_iff _ _).2 (interp_lt_of_lt (ψ₀ := lowerCollar ∘ Skein.Height.up)
        (ψ₁ := lowerCollar) (lowerCollar_neg _) (lowerCollar_neg _) u)
    · rw [← hq]
      exact (h.mem_left_iff _ _).2 (interp_lt_of_lt (ψ₀ := lowerCollar ∘ Skein.Height.down)
        (ψ₁ := pushDown ∘ lowerCollar) (lowerCollar_neg _) ((hy1low _).trans (by norm_num)) u)
    · rw [← hx]
      exact h.bicollarMap_mem_left
        (fun t ht => interp_lt_of_lt ht ((pushDown_le_self t).trans_lt ht) u) x.2
  · rw [hset, hK, interp_zero, interp_zero, interp_zero, Manifold.bicollarMap_id h.injective]
    rfl
  · rw [hset, hK', interp_one, interp_one, interp_one, Set.image_image]
    rfl

/-- The balance of the collar action, as an isotopy in the ambient manifold: a link of the collar
of the lower side, together with a link of the lower side off the collar and a link of the
upper side, is isotopic to the same link in the collar of the upper side, together with the link
of the lower side and the link of the upper side pushed away from its end. -/
theorem bandIsotopic_balance (h : IsSplittingCollar oS oR oN B U₁ U₂)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {L₁ : FramedLink I U₁} {L₂ : FramedLink I U₂}
    {M M' : FramedLink I N}
    (hoff : ∀ p t, B (p, t) ∈ Subtype.val '' (L₁ : Set U₁) → t ≤ -1)
    (hM : (M : Set N) =
      (fun q : S × ℝ => B (q.1, lowerCollar q.2)) '' (L : Set (S × ℝ)) ∪
        Subtype.val '' (L₁ : Set U₁) ∪ Subtype.val '' (L₂ : Set U₂))
    (hM' : (M' : Set N) =
      (fun q : S × ℝ => B (q.1, upperCollar q.2)) '' (L : Set (S × ℝ)) ∪
        Subtype.val '' (L₁ : Set U₁) ∪
          Manifold.bicollarMap B pushUp '' (Subtype.val '' (L₂ : Set U₂))) :
    M.BandIsotopic M' := by
  have hκ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => interp lowerCollar upperCollar p.1 p.2) :=
    contDiff_interp isReparam_lowerCollar.1 isReparam_upperCollar.1
  have hid : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (id : ℝ → ℝ) p.2) := contDiff_snd
  have hψ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => interp id pushUp p.1 p.2) :=
    contDiff_interp contDiff_id isReparam_pushUp.1
  have hr : ∀ u, IsReparam (interp id pushUp u) := fun u =>
    isReparam_id.interp isReparam_pushUp u
  have ha : ∀ u t, 6 ≤ |t| → interp id pushUp u t = t := fun u t ht =>
    interp_eq_of_eq rfl (pushUp_of_six_le_abs ht) u
  obtain ⟨n, G, hG, hset, -⟩ := FramedLink.exists_isBandDeformation_triple
    (isMovingPiece_bicollar h.isLocalDiffeomorph h.injective hκ
      (fun u => isReparam_lowerCollar.interp isReparam_upperCollar u) (L : Set (S × ℝ)))
    (isMovingPiece_bicollarMap (ψ := fun _ => id) (a := 0) h.isLocalDiffeomorph h.injective hid
      (fun _ => isReparam_id) (fun _ _ _ => rfl) U₁ (L₁ : Set U₁))
    (isMovingPiece_bicollarMap h.isLocalDiffeomorph h.injective hψ hr ha U₂ (L₂ : Set U₂))
    (fun u _ => disjoint_bicollar_bicollarMap_of_lt h.injective
      (κ := interp lowerCollar upperCollar u) (ψ := id)
      (θ := (1 - Real.smoothTransition u) * (-1) + Real.smoothTransition u * 0)
      (fun t => lt_interp (neg_one_lt_lowerCollar t) (upperCollar_pos t) u)
      (fun p t hm => by
        have h1 := hoff p t hm
        have h2 := Real.smoothTransition.nonneg u
        simp only [id]
        linarith) _)
    (fun u _ => disjoint_bicollar_bicollarMap_of_gt h.injective
      (κ := interp lowerCollar upperCollar u) (ψ := interp id pushUp u)
      (θ := (1 - Real.smoothTransition u) * 0 + Real.smoothTransition u * 1)
      (fun t => interp_lt (lowerCollar_neg t) (upperCollar_lt_one t) u)
      (fun p t hm => (lt_interp (h.pos_of_mem_right hm) (one_lt_pushUp (h.pos_of_mem_right hm))
        u).le) _)
    (fun u _ => disjoint_bicollarMap_bicollarMap h.injective h.disjoint (ψ := id)
      (ψ' := interp id pushUp u) (θ := 0)
      (fun p t hm => h.neg_of_mem_left hm)
      (fun p t hm => (lt_interp_of_lt (h.pos_of_mem_right hm)
        ((h.pos_of_mem_right hm).trans_le (self_le_pushUp t)) u).le))
  refine hG.bandIsotopic ?_ ?_
  · rw [hset, hM, interp_zero, interp_zero, Manifold.bicollarMap_id h.injective]
    rfl
  · rw [hset, hM', interp_one, interp_one, Manifold.bicollarMap_id h.injective,
      Set.image_image]
    rfl

end IsSplittingCollar

end Splitting

/-! ### The characterising properties of the pairing and of the collar action -/

section Characterisation

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {G₁ : Type*}
  [TopologicalSpace G₁] {I₁ : ModelWithCorners ℝ E₁ G₁} {H₁ : Type*} [TopologicalSpace H₁]
  [ChartedSpace G₁ H₁] [IsManifold I₁ ∞ H₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {G₂ : Type*}
  [TopologicalSpace G₂] {I₂ : ModelWithCorners ℝ E₂ G₂} {H₂ : Type*} [TopologicalSpace H₂]
  [ChartedSpace G₂ H₂] [IsManifold I₂ ∞ H₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {G₃ : Type*}
  [TopologicalSpace G₃] {I₃ : ModelWithCorners ℝ E₃ G₃} {M₃ : Type*} [TopologicalSpace M₃]
  [ChartedSpace G₃ M₃] [IsManifold I₃ ∞ M₃]

/-- The bilinear map `P` of skein modules is a union pairing for the maps `φ₁ : H₁ → M₃` and
`φ₂ : H₂ → M₃`: it sends the classes of framed links `L₁` of `H₁` and `L₂` of `H₂` to the class
of every framed link of `M₃` whose set of points is `φ₁(L₁) ∪ φ₂(L₂)`. -/
def IsUnionPairing (o₁ : Manifold.Orientation I₁ H₁) (o₂ : Manifold.Orientation I₂ H₂)
    (o : Manifold.Orientation I₃ M₃) (φ₁ : H₁ → M₃) (φ₂ : H₂ → M₃) (R : Type*) [CommRing R]
    (A : Rˣ) (P : SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule o R A) : Prop :=
  ∀ (L₁ : FramedLink I₁ H₁) (L₂ : FramedLink I₂ H₂) (L : FramedLink I₃ M₃),
    (L : Set M₃) = φ₁ '' (L₁ : Set H₁) ∪ φ₂ '' (L₂ : Set H₂) →
      P (SkeinModule.mk o₁ R A L₁) (SkeinModule.mk o₂ R A L₂) = SkeinModule.mk o R A L

/-- The bilinear map `act` of skein modules is a collar action for the map `i : H₂ → H₁`: it
sends the classes of a framed link `L` of `H₂` and of a framed link `L'` of `H₁` that does not
meet the range of `i` to the class of every framed link of `H₁` whose set of points is
`i(L) ∪ L'`. -/
def IsCollarAction (oT : Manifold.Orientation I₂ H₂) (o₁ : Manifold.Orientation I₁ H₁)
    (i : H₂ → H₁) (R : Type*) [CommRing R] (A : Rˣ)
    (act : SkeinModule oT R A →ₗ[R] SkeinModule o₁ R A →ₗ[R] SkeinModule o₁ R A) : Prop :=
  ∀ (L : FramedLink I₂ H₂) (L' K : FramedLink I₁ H₁), Disjoint (range i) (L' : Set H₁) →
    (K : Set H₁) = i '' (L : Set H₂) ∪ (L' : Set H₁) →
      act (SkeinModule.mk oT R A L) (SkeinModule.mk o₁ R A L') = SkeinModule.mk o₁ R A K

end Characterisation

/-! ### The collar action for a separating collar -/

section Action

variable [FiniteDimensional ℝ F] [IsManifold J ∞ S] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace S] [BoundarylessManifold I N]
  {oS : Manifold.Orientation J S} {oR : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))}
  {oN : Manifold.Orientation I N} {B : S × ℝ → N} {U₁ U₂ : TopologicalSpace.Opens N}
  {o₁ : Manifold.Orientation I U₁} {o₂ : Manifold.Orientation I U₂} {i : S × ℝ → U₁}
  {R : Type*} [CommRing R] {A : Rˣ}

omit [FiniteDimensional ℝ F] [IsManifold J ∞ S] [IsManifold I ∞ N] [T2Space N] [CompactSpace S]
  [BoundarylessManifold I N] in
/-- A reparametrised copy of a smooth collar is smooth. -/
theorem contMDiff_bicollar_comp (hB : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ B) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ (fun q : S × ℝ => B (q.1, κ q.2)) :=
  hB.comp (contMDiff_fst.prodMk (hκ.contMDiff.comp contMDiff_snd))

namespace IsSplittingCollar

omit [T2Space N] [CompactSpace S] [BoundarylessManifold I N] in
/-- The collar of the end of the lower side is smooth. -/
theorem contMDiff_collar (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2)) : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ i :=
  contMDiff_of_coe_eq hi
    (contMDiff_bicollar_comp h.isLocalDiffeomorph.contMDiff isReparam_lowerCollar.1)

omit [T2Space N] [CompactSpace S] [BoundarylessManifold I N] in
/-- The collar of the end of the lower side is injective. -/
theorem injective_collar (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2)) : Injective i :=
  injective_of_coe_eq hi
    (Manifold.injective_bicollar_comp h.injective isReparam_lowerCollar.strictMono.injective)

omit [T2Space N] [CompactSpace S] [BoundarylessManifold I N] in
/-- The collar of the end of the lower side preserves orientation. -/
theorem preserves_collar (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2)) :
    (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves o₁ i :=
  preserves_of_coe_eq hU₁ hi
    (contMDiff_bicollar_comp h.isLocalDiffeomorph.contMDiff isReparam_lowerCollar.1)
    (preserves_bicollar_comp h.isLocalDiffeomorph h.preserves isReparam_lowerCollar)

omit [BoundarylessManifold I N] in
/-- The lower side has a smooth injective orientation-preserving self-map, moving its points
along the collar, whose range does not meet the collar of the end. -/
theorem exists_shiftLeft (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2)) :
    ∃ sh : U₁ → U₁, (∀ x, (sh x : N) = Manifold.bicollarMap B pushDown x) ∧
      ContMDiff I I ∞ sh ∧ Injective sh ∧ o₁.Preserves o₁ sh ∧ Disjoint (range i) (range sh) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmem : ∀ x : U₁, Manifold.bicollarMap B pushDown x ∈ U₁ := fun x =>
    h.bicollarMap_mem_left (fun t ht => (pushDown_le_self t).trans_lt ht) x.2
  have hsm : ContMDiff I I ∞ (Manifold.bicollarMap B pushDown) :=
    Manifold.contMDiff_bicollarMap h.isLocalDiffeomorph h.injective isReparam_pushDown.1
      (fun t ht => pushDown_of_six_le_abs ht)
  have hsm' : ContMDiff I I ∞ (fun x : U₁ => Manifold.bicollarMap B pushDown x) :=
    hsm.comp contMDiff_subtype_val
  refine ⟨fun x => ⟨_, hmem x⟩, fun x => rfl, contMDiff_of_coe_eq (fun x => rfl) hsm',
    injective_of_coe_eq (fun x => rfl)
      ((Manifold.injective_bicollarMap h.injective
        isReparam_pushDown.strictMono.injective).comp Subtype.val_injective),
    preserves_of_coe_eq hU₁ (fun x => rfl) hsm' (fun x => ?_), ?_⟩
  · exact (preserves_bicollarMap h.isLocalDiffeomorph h.injective h.preserves isReparam_pushDown
      (fun t ht => pushDown_of_six_le_abs ht) (x : N)).comp (hU₁ x)
      ((hsm _).mdifferentiableAt hn) (contMDiff_subtype_val.mdifferentiableAt hn)
  · rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨x, hx⟩
    have hx' : Manifold.bicollarMap B pushDown (x : N) = B (q.1, lowerCollar q.2) := by
      rw [← hi q, ← hx]
    exact Manifold.bicollar_comp_ne_bicollarMap_of_lt h.injective (A := (U₁ : Set N)) (θ := -1)
      neg_one_lt_lowerCollar
      (fun p t hm => (pushDown_lt_neg_one ((h.mem_left_iff p t).1 hm)).le) q x.2 hx'.symm

omit [BoundarylessManifold I N] in
/-- The upper side has a collar of its end and a smooth injective orientation-preserving
self-map, moving its points along the collar, whose range does not meet that collar. -/
theorem exists_upper (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₂ : o₂.Preserves oN (Subtype.val : U₂ → N)) :
    ∃ (j : S × ℝ → U₂) (sh : U₂ → U₂), (∀ q, (j q : N) = B (q.1, upperCollar q.2)) ∧
      (∀ x, (sh x : N) = Manifold.bicollarMap B pushUp x) ∧
      ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ j ∧ Injective j ∧
      (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves o₂ j ∧
      ContMDiff I I ∞ sh ∧ Injective sh ∧ o₂.Preserves o₂ sh ∧ Disjoint (range j) (range sh) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmem : ∀ x : U₂, Manifold.bicollarMap B pushUp x ∈ U₂ := fun x =>
    h.bicollarMap_mem_right (fun t ht => ht.trans_le (self_le_pushUp t)) x.2
  have hsm : ContMDiff I I ∞ (Manifold.bicollarMap B pushUp) :=
    Manifold.contMDiff_bicollarMap h.isLocalDiffeomorph h.injective isReparam_pushUp.1
      (fun t ht => pushUp_of_six_le_abs ht)
  have hsm' : ContMDiff I I ∞ (fun x : U₂ => Manifold.bicollarMap B pushUp x) :=
    hsm.comp contMDiff_subtype_val
  have hjs := contMDiff_bicollar_comp h.isLocalDiffeomorph.contMDiff isReparam_upperCollar.1
  refine ⟨fun q => ⟨B (q.1, upperCollar q.2), (h.mem_right_iff _ _).2 (upperCollar_pos _)⟩,
    fun x => ⟨_, hmem x⟩, fun q => rfl, fun x => rfl, contMDiff_of_coe_eq (fun q => rfl) hjs,
    injective_of_coe_eq (fun q => rfl)
      (Manifold.injective_bicollar_comp h.injective isReparam_upperCollar.strictMono.injective),
    preserves_of_coe_eq hU₂ (fun q => rfl) hjs
      (preserves_bicollar_comp h.isLocalDiffeomorph h.preserves isReparam_upperCollar),
    contMDiff_of_coe_eq (fun x => rfl) hsm',
    injective_of_coe_eq (fun x => rfl)
      ((Manifold.injective_bicollarMap h.injective
        isReparam_pushUp.strictMono.injective).comp Subtype.val_injective),
    preserves_of_coe_eq hU₂ (fun x => rfl) hsm' (fun x => ?_), ?_⟩
  · exact (preserves_bicollarMap h.isLocalDiffeomorph h.injective h.preserves isReparam_pushUp
      (fun t ht => pushUp_of_six_le_abs ht) (x : N)).comp (hU₂ x)
      ((hsm _).mdifferentiableAt hn) (contMDiff_subtype_val.mdifferentiableAt hn)
  · rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨x, hx⟩
    have hx' : Manifold.bicollarMap B pushUp (x : N) = B (q.1, upperCollar q.2) :=
      congrArg Subtype.val hx
    exact Manifold.bicollar_comp_ne_bicollarMap_of_gt h.injective (A := (U₂ : Set N)) (θ := 1)
      upperCollar_lt_one
      (fun p t hm => (one_lt_pushUp ((h.mem_right_iff p t).1 hm)).le) q x.2 hx'.symm

/-- **Existence of the collar action.**  For a separating collar there is a bilinear map of
skein modules sending the classes of a framed link `L` of the collar and of a framed link `L'`
of the lower side off the collar to the class of `i(L) ∪ L'`. -/
theorem exists_isCollarAction (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2)) :
    ∃ act, IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act := by
  obtain ⟨sh, hsh, hshs, hshi, hsho, hd⟩ := h.exists_shiftLeft hU₁ hi
  have his := h.contMDiff_collar hi
  have hii := h.injective_collar hi
  have hio := h.preserves_collar hU₁ hi
  obtain ⟨act, hact⟩ := SkeinModule.exists_bilinear_union (R := R) (A := A) his hii hio hshs hshi
    hsho hd
  refine ⟨act, fun L L' K hoff hK => ?_⟩
  obtain ⟨K', hK'⟩ := FramedLink.exists_coe_eq_image_union_image his hii hio hshs hshi hsho hd
    L L'
  rw [hact L L' K' hK']
  refine (SkeinModule.mk_eq_of_isotopic o₁ R A (FramedLink.BandIsotopic.isotopic ?_)).symm
  refine h.bandIsotopic_collar_union (L := L)
    (fun p t hm => h.le_neg_one_of_disjoint hi hoff hm) ?_ ?_
  · rw [hK, image_union, image_image]
    simp only [hi]
  · rw [hK', image_union, image_image, image_image, image_image]
    simp only [hi, hsh]

/-- Every framed link of the lower side is isotopic to a framed link off the collar. -/
theorem exists_isotopic_disjoint_collar (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2)) (L' : FramedLink I U₁) :
    ∃ L'' : FramedLink I U₁, L'.IsotopicB L'' ∧ Disjoint (range i) (L'' : Set U₁) := by
  obtain ⟨sh, hsh, hshs, hshi, hsho, hd⟩ := h.exists_shiftLeft hU₁ hi
  have hc := FramedLink.coe_map hshs hshi hsho L'
  refine ⟨L'.map sh, FramedLink.BandIsotopic.isotopic (h.bandIsotopic_pushDown ?_), ?_⟩
  · rw [hc, image_image, image_image]
    simp only [hsh]
  · rw [hc]
    exact hd.mono_right (image_subset_range _ _)

omit [CompactSpace S] [BoundarylessManifold I N] in
/-- A framed link of the collar and a framed link of the lower side off the collar form a framed
link of the lower side. -/
theorem exists_coe_eq_collar_union (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2)) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    {L' : FramedLink I U₁} (hoff : Disjoint (range i) (L' : Set U₁)) :
    ∃ K : FramedLink I U₁, (K : Set U₁) = i '' (L : Set (S × ℝ)) ∪ (L' : Set U₁) :=
  ⟨_, FramedLink.coe_map_union (h.contMDiff_collar hi) (h.injective_collar hi)
    (h.preserves_collar hU₁ hi) L hoff⟩

/-- **Uniqueness of the collar action.**  Two collar actions for a separating collar are
equal. -/
theorem isCollarAction_unique (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2))
    {act act' : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A →ₗ[R]
      SkeinModule o₁ R A →ₗ[R] SkeinModule o₁ R A}
    (hact : IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act)
    (hact' : IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act') :
    act = act' := by
  refine SkeinModule.hom_ext _ R A fun L => SkeinModule.hom_ext o₁ R A fun L' => ?_
  obtain ⟨L'', hiso, hoff⟩ := h.exists_isotopic_disjoint_collar hU₁ hi L'
  obtain ⟨K, hK⟩ := h.exists_coe_eq_collar_union hU₁ hi L hoff
  rw [SkeinModule.mk_eq_of_isotopic o₁ R A hiso, hact L L'' K hoff hK, hact' L L'' K hoff hK]

/-- **The collar action is unital**: the class of the empty link acts as the identity. -/
theorem isCollarAction_empty [T2Space S] [IsManifold J ∞ S] (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2))
    {act : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A →ₗ[R]
      SkeinModule o₁ R A →ₗ[R] SkeinModule o₁ R A}
    (hact : IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act)
    (u : SkeinModule o₁ R A) : act (SkeinModule.mk _ R A ∅) u = u := by
  have key : act (SkeinModule.mk _ R A ∅) = LinearMap.id := by
    refine SkeinModule.hom_ext o₁ R A fun L' => ?_
    obtain ⟨L'', hiso, hoff⟩ := h.exists_isotopic_disjoint_collar hU₁ hi L'
    rw [SkeinModule.mk_eq_of_isotopic o₁ R A hiso]
    exact hact ∅ L'' L'' hoff (by rw [FramedLink.coe_empty, image_empty, empty_union])
  rw [key]
  rfl

/-- **The collar action is compatible with stacking**: a framed link of the collar which is the
stack of `Lx` above `Ly` acts as `Ly` followed by `Lx`. -/
theorem isCollarAction_stack (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2))
    {act : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A →ₗ[R]
      SkeinModule o₁ R A →ₗ[R] SkeinModule o₁ R A}
    (hact : IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act)
    {Lx Ly Kxy : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hKxy : (Kxy : Set (S × ℝ)) = Prod.map id Skein.Height.up '' (Lx : Set (S × ℝ)) ∪
      Prod.map id Skein.Height.down '' (Ly : Set (S × ℝ)))
    (u : SkeinModule o₁ R A) :
    act (SkeinModule.mk _ R A Kxy) u =
      act (SkeinModule.mk _ R A Lx) (act (SkeinModule.mk _ R A Ly) u) := by
  have key : act (SkeinModule.mk _ R A Kxy) =
      (act (SkeinModule.mk _ R A Lx)).comp (act (SkeinModule.mk _ R A Ly)) := by
    refine SkeinModule.hom_ext o₁ R A fun L' => ?_
    obtain ⟨sh, hsh, hshs, hshi, hsho, hd⟩ := h.exists_shiftLeft hU₁ hi
    obtain ⟨L'', hiso, hoff⟩ := h.exists_isotopic_disjoint_collar hU₁ hi L'
    obtain ⟨K₁, hK₁⟩ := h.exists_coe_eq_collar_union hU₁ hi Kxy hoff
    obtain ⟨K₂, hK₂⟩ := h.exists_coe_eq_collar_union hU₁ hi Ly hoff
    have hc := FramedLink.coe_map hshs hshi hsho K₂
    have hoff₃ : Disjoint (range i) ((K₂.map sh : FramedLink I U₁) : Set U₁) := by
      rw [hc]
      exact hd.mono_right (image_subset_range _ _)
    obtain ⟨K₄, hK₄⟩ := h.exists_coe_eq_collar_union hU₁ hi Lx hoff₃
    have h23 : SkeinModule.mk o₁ R A K₂ = SkeinModule.mk o₁ R A (K₂.map sh) := by
      refine SkeinModule.mk_eq_of_isotopic o₁ R A
        (FramedLink.BandIsotopic.isotopic (h.bandIsotopic_pushDown ?_))
      rw [hc, image_image, image_image]
      simp only [hsh]
    rw [LinearMap.comp_apply, SkeinModule.mk_eq_of_isotopic o₁ R A hiso, hact Kxy L'' K₁ hoff hK₁,
      hact Ly L'' K₂ hoff hK₂, h23, hact Lx _ K₄ hoff₃ hK₄]
    refine SkeinModule.mk_eq_of_isotopic o₁ R A (FramedLink.BandIsotopic.isotopic ?_)
    refine h.bandIsotopic_assoc (Lx := Lx) (Ly := Ly)
      (fun p t hm => h.le_neg_one_of_disjoint hi hoff hm) ?_ ?_
    · rw [hK₁, hKxy]
      simp only [image_union, image_image, hi, Prod.map_fst, Prod.map_snd, id]
    · rw [hK₄, hc, hK₂]
      simp only [image_union, image_image, hi, hsh, Manifold.bicollarMap_apply h.injective,
        union_assoc]
  rw [key]
  rfl

omit [T2Space N] [CompactSpace S] [BoundarylessManifold I N] in
/-- The two sides of a separating collar have a union pairing with values in the skein module
of the ambient manifold. -/
theorem exists_isUnionPairing [T2Space N] (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hU₂ : o₂.Preserves oN (Subtype.val : U₂ → N)) :
    ∃ P, IsUnionPairing o₁ o₂ oN (Subtype.val : U₁ → N) (Subtype.val : U₂ → N) R A P :=
  SkeinModule.exists_bilinear_union contMDiff_subtype_val Subtype.val_injective hU₁
    contMDiff_subtype_val Subtype.val_injective hU₂
    (by rw [Subtype.range_coe, Subtype.range_coe]; exact h.disjoint)

omit [T2Space N] [CompactSpace S] [BoundarylessManifold I N] in
/-- **Uniqueness of the union pairing.**  Two union pairings of the two sides of a separating
collar are equal: a framed link of the lower side and a framed link of the upper side always
form a framed link of the ambient manifold. -/
theorem isUnionPairing_unique [T2Space N] (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hU₂ : o₂.Preserves oN (Subtype.val : U₂ → N))
    {P P' : SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule oN R A}
    (hP : IsUnionPairing o₁ o₂ oN (Subtype.val : U₁ → N) (Subtype.val : U₂ → N) R A P)
    (hP' : IsUnionPairing o₁ o₂ oN (Subtype.val : U₁ → N) (Subtype.val : U₂ → N) R A P') :
    P = P' := by
  refine SkeinModule.hom_ext o₁ R A fun L₁ => SkeinModule.hom_ext o₂ R A fun L₂ => ?_
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
    Subtype.val_injective hU₁ contMDiff_subtype_val Subtype.val_injective hU₂
    (by rw [Subtype.range_coe, Subtype.range_coe]; exact h.disjoint) L₁ L₂
  rw [hP L₁ L₂ K hK, hP' L₁ L₂ K hK]

/-- **The collar action has adjoints.**  For a separating collar, the action of every skein of
the collar on the skein module of the lower side has an adjoint, for the union pairing of the
two sides, on the skein module of the upper side: a link of the collar of the lower side can be
moved across to the collar of the upper side. -/
theorem isCollarAction_adjoint (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hU₂ : o₂.Preserves oN (Subtype.val : U₂ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2))
    {act : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A →ₗ[R]
      SkeinModule o₁ R A →ₗ[R] SkeinModule o₁ R A}
    (hact : IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act)
    {P : SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule oN R A}
    (hP : IsUnionPairing o₁ o₂ oN (Subtype.val : U₁ → N) (Subtype.val : U₂ → N) R A P)
    (x : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A) :
    ∃ g : SkeinModule o₂ R A → SkeinModule o₂ R A, ∀ u v, P (act x u) v = P u (g v) := by
  obtain ⟨j, sh, hj, hsh, hjs, hji, hjo, hshs, hshi, hsho, hd⟩ := h.exists_upper (o₂ := o₂) hU₂
  obtain ⟨act', hact'⟩ := SkeinModule.exists_bilinear_union (R := R) (A := A) hjs hji hjo hshs
    hshi hsho hd
  have hvd : Disjoint (range (Subtype.val : U₁ → N)) (range (Subtype.val : U₂ → N)) := by
    rw [Subtype.range_coe, Subtype.range_coe]
    exact h.disjoint
  -- the identity on classes of framed links
  have key : ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (L₁ : FramedLink I U₁)
      (L₂ : FramedLink I U₂),
      P (act (SkeinModule.mk _ R A L) (SkeinModule.mk o₁ R A L₁)) (SkeinModule.mk o₂ R A L₂) =
        P (SkeinModule.mk o₁ R A L₁)
          (act' (SkeinModule.mk _ R A L) (SkeinModule.mk o₂ R A L₂)) := by
    intro L L₁ L₂
    obtain ⟨L₁', hiso, hoff⟩ := h.exists_isotopic_disjoint_collar hU₁ hi L₁
    obtain ⟨K, hK⟩ := h.exists_coe_eq_collar_union hU₁ hi L hoff
    obtain ⟨K', hK'⟩ := FramedLink.exists_coe_eq_image_union_image hjs hji hjo hshs hshi hsho hd
      L L₂
    obtain ⟨M, hM⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
      Subtype.val_injective hU₁ contMDiff_subtype_val Subtype.val_injective hU₂ hvd K L₂
    obtain ⟨M', hM'⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
      Subtype.val_injective hU₁ contMDiff_subtype_val Subtype.val_injective hU₂ hvd L₁' K'
    rw [SkeinModule.mk_eq_of_isotopic o₁ R A hiso, hact L L₁' K hoff hK, hact' L L₂ K' hK',
      hP K L₂ M hM, hP L₁' K' M' hM']
    refine SkeinModule.mk_eq_of_isotopic oN R A (FramedLink.BandIsotopic.isotopic ?_)
    refine h.bandIsotopic_balance (L := L) (L₁ := L₁') (L₂ := L₂)
      (fun p t hm => h.le_neg_one_of_disjoint hi hoff hm) ?_ ?_
    · rw [hM, hK]
      simp only [image_union, image_image, hi]
    · rw [hM', hK']
      simp only [image_union, image_image, hj, hsh]
      rw [union_left_comm, union_assoc]
  -- extension by linearity in each of the three variables
  have h1 : ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (L₁ : FramedLink I U₁),
      P (act (SkeinModule.mk _ R A L) (SkeinModule.mk o₁ R A L₁)) =
        (P (SkeinModule.mk o₁ R A L₁)).comp (act' (SkeinModule.mk _ R A L)) := fun L L₁ =>
    SkeinModule.hom_ext o₂ R A fun L₂ => key L L₁ L₂
  have h2 : ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (v : SkeinModule o₂ R A),
      (P.flip v).comp (act (SkeinModule.mk _ R A L)) =
        P.flip (act' (SkeinModule.mk _ R A L) v) := fun L v =>
    SkeinModule.hom_ext o₁ R A fun L₁ => LinearMap.congr_fun (h1 L L₁) v
  have h3 : ∀ (u : SkeinModule o₁ R A) (v : SkeinModule o₂ R A),
      (P.flip v).comp (act.flip u) = (P u).comp (act'.flip v) := fun u v =>
    SkeinModule.hom_ext _ R A fun L => LinearMap.congr_fun (h2 L v) u
  exact ⟨act' x, fun u v => LinearMap.congr_fun (h3 u v) x⟩

end IsSplittingCollar

end Action

end WRT
