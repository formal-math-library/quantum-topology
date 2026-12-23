import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Complement
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.SurgeredPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SamePieces

/-!
# A Seifert decomposition as a filling of blocks

The base is glued from the sphere less small discs and a torus less a disc for each handle, some
of the discs being those of the charts. A filling of the exterior of blocks over the discs in
which the chains are filled along the slopes of the decomposition and the handles are products is
then the decomposed manifold, by a map which is the product over the part outside the blocks.

## Main definitions

* `Canon.IsBaseGluing`: the gluing of the base.

## Main results

* `Canon.SeifertDecomposition.exists_homeomorph_filling`.
-/

noncomputable section

open Set Metric Topology Sum
open scoped Manifold

namespace Canon

/-- The surface is glued from the sphere less the discs of the handles and the torus less a disc
for each handle along their rims, the other discs being those of the charts. -/
structure IsBaseGluing {S : Type*} [TopologicalSpace S] {m g : ℕ} (y : Fin m ⊕ Fin g → ℂ) (ρ : ℝ)
    (d : ℂ → Torus) (chart : Fin m → ℂ → S) (e : OnePoint ℂ → S) (f : Fin g → Torus → S) :
    Prop where
  continuousOn : ContinuousOn e (blocksComplement (y ∘ inr) ρ)
  injOn : InjOn e (blocksComplement (y ∘ inr) ρ)
  continuousOn_torus : ∀ k, ContinuousOn (f k) (d '' ball 0 1)ᶜ
  injOn_torus : ∀ k, InjOn (f k) (d '' ball 0 1)ᶜ
  rim : ∀ k, ∀ z : Circle, f k (d z) = e ↑(y (inr k) + ρ * z)
  apply_disc : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, e ↑(y (inl i) + ρ * x) = chart i x
  cover : e '' blocksComplement (y ∘ inr) ρ ∪ ⋃ k, f k '' (d '' ball 0 1)ᶜ = univ
  meet : ∀ k, ∀ p ∈ blocksComplement (y ∘ inr) ρ, ∀ t ∈ (d '' ball 0 1)ᶜ, e p = f k t →
    t ∈ d '' sphere 0 1
  disjoint : Pairwise fun k l => Disjoint (f k '' (d '' ball 0 1)ᶜ) (f l '' (d '' ball 0 1)ᶜ)

theorem mem_blocksComplement_of_rim {κ : Type*} {c : κ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : Pairwise fun a b => Disjoint (closedBall (c a) ρ) (closedBall (c b) ρ)) (b : κ)
    (z : Circle) : ((c b + ρ * z : ℂ) : OnePoint ℂ) ∈ blocksComplement c ρ := by
  intro hm
  obtain ⟨a, v, hv, e⟩ := mem_iUnion.1 hm
  obtain rfl := OnePoint.coe_injective e
  have hb : ‖c b + ρ * (z : ℂ) - c b‖ = ρ := by simp [abs_of_pos hρ, Circle.norm_coe]
  rcases eq_or_ne a b with rfl | hab
  · exact (mem_ball_iff_norm.1 hv).ne hb
  · exact disjoint_left.1 (hd hab) (ball_subset_closedBall hv) (mem_closedBall_iff_norm.2 hb.le)

theorem blocksComplement_subset_inr {m g : ℕ} (y : Fin m ⊕ Fin g → ℂ) (ρ : ℝ) :
    blocksComplement y ρ ⊆ blocksComplement (y ∘ inr) ρ :=
  compl_subset_compl.2 (iUnion_subset fun k => subset_iUnion_of_subset (inr k) Subset.rfl)

theorem isCompact_blocksComplement {κ : Type*} (c : κ → ℂ) (ρ : ℝ) :
    IsCompact (blocksComplement c ρ) :=
  (isClosed_blocksComplement c ρ).isCompact

namespace SeifertDecomposition

variable {M : ClosedOrientedManifold 3} [T2Space M.carrier] (D : SeifertDecomposition M)
  {ι : Type*} [Finite ι] {y : Fin D.count ⊕ Fin D.genus → ℂ} {ρ R : ℝ}
  {T : ι → SolidTorus → SphereThree} {o : ι} {block : {x // x ≠ o} → Fin D.count ⊕ Fin D.genus}
  {N : Type*} [TopologicalSpace N] [T2Space N] {j : tubeExterior T → N}
  {h : ι → SolidTorus → N} {d : ℂ → Torus}
  {e : OnePoint ℂ → (StandardCollar.surface D.genus).carrier}
  {f : Fin D.genus → Torus → (StandardCollar.surface D.genus).carrier}

/-- The filling is the decomposed manifold, by a map which over the sphere less the discs of the
blocks is the product. -/
theorem exists_homeomorph_filling (H : IsBlockTubes y ρ R T o block)
    (hf : IsDehnFillingBy H.family.boundaryTorus
      (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) j h)
    (hglue : ∀ t, j (H.family.boundaryTorus o (t.2, t.1)) = h o (SolidTorus.boundaryMap t))
    (hO : IsCompact (d '' ball (0 : ℂ) 1)ᶜ)
    (base : IsBaseGluing y ρ d D.chart e f)
    {A : Fin D.count → Torus ≃ₜ Torus}
    (hA : ∀ i, (Slope.ofCoprime (D.p i) (D.q i) (D.isCoprime i)).IsRepresentedBy
      (A i '' SolidTorus.meridian))
    {Fc : Fin D.count → SolidTorus → N}
    (hFc : ∀ i, IsBlockFilling y ρ block j h (inl i) (SolidTorus.boundaryMap ∘ (A i).symm) (Fc i))
    {φd : Torus → Circle × ((d '' ball 0 1)ᶜ : Set Torus)}
    (hφd : ∀ t, (φd t).1 = t.1 ∧ ((φd t).2 : Torus) = d t.2)
    {Fh : Fin D.genus → Circle × ((d '' ball 0 1)ᶜ : Set Torus) → N}
    (hFh : ∀ k, IsBlockFilling y ρ block j h (inr k) φd (Fh k)) :
    ∃ Φ : N ≃ₜ M.carrier, ∀ u ∈ blocksComplement y ρ, ∀ z,
      Φ (surgeredMap R H.pos j (h o) (u, z)) = D.trivialisation (e u, z) := by
  let κ := Fin D.count ⊕ Fin D.genus
  let P : κ → Type :=
    Sum.elim (fun _ => SolidTorus) fun _ => Circle × ((d '' ball 0 1)ᶜ : Set Torus)
  let tP : ∀ b, TopologicalSpace (P b)
    | inl _ => (inferInstance : TopologicalSpace SolidTorus)
    | inr _ => (inferInstance : TopologicalSpace (Circle × ((d '' ball 0 1)ᶜ : Set Torus)))
  let φ : ∀ b, Torus → P b
    | inl i => SolidTorus.boundaryMap ∘ (A i).symm
    | inr _ => φd
  let F : ∀ b, P b → N
    | inl i => Fc i
    | inr k => Fh k
  have hF : ∀ b, IsBlockFilling y ρ block j h b (φ b) (F b) := fun b => by
    rcases b with i | k
    exacts [hFc i, hFh k]
  set Kb : Set (OnePoint ℂ ⊕ Fin D.genus × Torus) :=
    inl '' blocksComplement y ρ ∪ inr '' (univ ×ˢ (d '' ball 0 1)ᶜ) with hKb
  have hOc : IsClosed (d '' ball 0 1)ᶜ := hO.isClosed
  have hK : IsCompact Kb := ((isCompact_blocksComplement y ρ).image continuous_inl).union
    ((isCompact_univ.prod hO).image continuous_inr)
  let E : OnePoint ℂ ⊕ Fin D.genus × Torus → (StandardCollar.surface D.genus).carrier :=
    Sum.elim e fun x => f x.1 x.2
  have hsub := blocksComplement_subset_inr y ρ
  have hrimP : ∀ b z, ((y b + ρ * (z : Circle) : ℂ) : OnePoint ℂ) ∈ blocksComplement y ρ :=
    mem_blocksComplement_of_rim H.radius_pos H.disjoint
  have hinlP : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1,
      ((y (inl i) + ρ * x : ℂ) : OnePoint ℂ) ∈ blocksComplement (y ∘ inr) ρ := by
    intro i x hx hm
    obtain ⟨k, v, hv, ev⟩ := mem_iUnion.1 hm
    obtain rfl := OnePoint.coe_injective ev
    exact disjoint_left.1 (H.disjoint (inl_ne_inr (a := i) (b := k)))
      (H.add_mem (mem_closedBall_zero_iff.1 hx)) (ball_subset_closedBall hv)
  have hchart : ∀ i (w : Circle), D.chart i w = e ↑(y (inl i) + ρ * w) := fun i w =>
    (base.apply_disc i _ (mem_closedBall_zero_iff.2 (Circle.norm_coe w).le)).symm
  have himage : E '' Kb = (⋃ i, D.chart i '' ball 0 1)ᶜ := by
    apply subset_antisymm
    · rintro _ ⟨b, hb, rfl⟩ hm
      obtain ⟨i, x, hx, ex⟩ := mem_iUnion.1 hm
      rw [← base.apply_disc i x (ball_subset_closedBall hx)] at ex
      have hq := hinlP i x (ball_subset_closedBall hx)
      have hxb : y (inl i) + ρ * x ∈ ball (y (inl i)) ρ := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos H.radius_pos]
        exact mul_lt_of_lt_one_right H.radius_pos (mem_ball_zero_iff.1 hx)
      rcases hb with ⟨p, hp, rfl⟩ | ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩
      · exact hp (mem_iUnion.2 ⟨inl i, _, hxb, base.injOn hq (hsub hp) ex⟩)
      · obtain ⟨z, hz, rfl⟩ := base.meet k _ hq t ht ex
        obtain ⟨z, rfl⟩ : ∃ v : Circle, (v : ℂ) = z := ⟨⟨z, hz⟩, rfl⟩
        rw [show E (inr (k, d z)) = f k (d z) from rfl, base.rim k z] at ex
        have := OnePoint.coe_injective (base.injOn hq (hsub (hrimP (inr k) z)) ex)
        exact disjoint_left.1 (H.disjoint (inl_ne_inr (a := i) (b := k)))
          (ball_subset_closedBall hxb) (this ▸ H.add_mem (Circle.norm_coe z).le)
    · intro s hs
      rcases (base.cover ▸ mem_univ s : s ∈ _ ∪ ⋃ k, _) with ⟨p, hp, rfl⟩ | hs'
      · by_cases hp' : p ∈ blocksComplement y ρ
        · exact ⟨inl p, .inl ⟨p, hp', rfl⟩, rfl⟩
        · obtain ⟨i | k, v, hv, rfl⟩ := mem_iUnion.1 (not_not.1 hp')
          · refine absurd (show e v ∈ ⋃ i, D.chart i '' ball 0 1 from
              mem_iUnion.2 ⟨i, (v - y (inl i)) / ρ, ?_, ?_⟩) hs
            · rw [mem_ball_zero_iff, norm_div, Complex.norm_real,
                Real.norm_of_nonneg H.radius_pos.le, div_lt_one H.radius_pos]
              exact mem_ball_iff_norm.1 hv
            · rw [← base.apply_disc i]
              · congr 2
                rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 H.radius_pos.ne'),
                  add_sub_cancel]
              · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
                  Real.norm_of_nonneg H.radius_pos.le, div_le_one H.radius_pos]
                exact (mem_ball_iff_norm.1 hv).le
          · exact absurd (show (v : OnePoint ℂ) ∈ ⋃ k, (↑) '' ball (y (inr k)) ρ from
              mem_iUnion.2 ⟨k, v, hv, rfl⟩) hp
      · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hs'
        exact ⟨inr (k, t), .inr ⟨_, ⟨mem_univ _, ht⟩, rfl⟩, rfl⟩
  have hEc : ContinuousOn E Kb := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_blocksComplement y ρ).preimage
      continuous_id |> IsClosedEmbedding.inl.isClosedMap _)
      (IsClosedEmbedding.inr.isClosedMap _ (isClosed_univ.prod hOc))
    · exact IsOpenEmbedding.inl.isInducing.continuousOn_image_iff.2 (base.continuousOn.mono hsub)
    · refine IsOpenEmbedding.inr.isInducing.continuousOn_image_iff.2 ?_
      exact continuousOn_prod_of_discrete_left.2 fun k =>
        (base.continuousOn_torus k).mono fun t ht => (ht : _ ∈ univ ×ˢ (d '' ball 0 1)ᶜ).2
  have hG := D.isDehnFillingBy_trivialisation
    (b := fun i w => inl ((y (inl i) + ρ * (w : ℂ) : ℂ) : OnePoint ℂ)) hK hEc himage
    (fun i w => .inl ⟨_, hrimP _ w, rfl⟩) (fun i w => (hchart i w).symm)
    fun i => continuous_inl.comp (OnePoint.continuous_coe.comp (by fun_prop))
  let fN : (OnePoint ℂ ⊕ Fin D.genus × Torus) × Circle → N := fun x =>
    x.1.elim (fun u => surgeredMap R H.pos j (h o) (u, x.2)) fun kt =>
      open Classical in
      if ht : kt.2 ∈ (d '' ball 0 1)ᶜ then Fh kt.1 (x.2, ⟨kt.2, ht⟩) else h o (SolidTorus.core x.2)
  let gM : (OnePoint ℂ ⊕ Fin D.genus × Torus) × Circle → M.carrier := fun x =>
    D.trivialisation (E x.1, x.2)
  have hFN : ∀ (k : Fin D.genus) t (ht : t ∈ (d '' ball 0 1)ᶜ) z, fN (inr (k, t), z) = Fh k (z, ⟨t, ht⟩) :=
    fun k t ht z => dif_pos ht
  have hφd' : ∀ t, φd t = (t.1, ⟨d t.2, (hφd t).2 ▸ (φd t).2.2⟩) := fun t =>
    Prod.ext (hφd t).1 (Subtype.ext (hφd t).2)
  have hfNc : ContinuousOn fN (Kb ×ˢ univ) := by
    rw [hKb, union_prod]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((IsClosedEmbedding.inl.isClosedMap _ (isClosed_blocksComplement y ρ)).prod isClosed_univ)
      ((IsClosedEmbedding.inr.isClosedMap _ (isClosed_univ.prod hOc)).prod isClosed_univ)
    · rw [← image_id (univ : Set Circle), ← prodMap_image_prod]
      exact (IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id).isInducing.continuousOn_image_iff.2
        (H.continuousOn_surgeredMap hf hglue)
    · rw [← image_id (univ : Set Circle), ← prodMap_image_prod]
      refine (IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).isInducing.continuousOn_image_iff.2 ?_
      rw [continuousOn_iff_continuous_domRestrict]
      refine (Continuous.congr
        (f := fun x : ((univ ×ˢ (d '' ball 0 1)ᶜ) ×ˢ univ : Set ((Fin D.genus × Torus) × Circle)) =>
          Fh x.1.1.1 (x.1.2, ⟨x.1.1.2, x.2.1.2⟩)) ?_ fun x => (hFN _ _ x.2.1.2 _).symm)
      exact (continuous_prod_of_discrete_left (f := fun q : Fin D.genus × Circle ×
        ((d '' ball 0 1)ᶜ : Set Torus) => Fh q.1 q.2) |>.2 fun k => (hFh k).isClosedEmbedding.continuous).comp
        ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)))
  have hdisj := H.disjoint_range hf hF
  have hmeetF := fun {x b p} hx => H.exists_of_surgeredMap_eq hf hF (x := x) (b := b) (p := p) hx
  have hEmem : ∀ b ∈ Kb, E b ∈ (range fun i => D.chart i 0)ᶜ := fun b hb => by
    rintro ⟨i, hi⟩
    exact (himage ▸ mem_image_of_mem E hb : E b ∈ (⋃ i, D.chart i '' ball 0 1)ᶜ)
      (mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, hi⟩)
  -- on the product the two maps have the same fibres
  have hfib : ∀ x ∈ Kb ×ˢ univ, ∀ x' ∈ Kb ×ˢ univ, fN x = fN x' ↔ gM x = gM x' := by
    have hseam : ∀ u k t (ht : t ∈ (d '' ball 0 1)ᶜ) z z', u ∈ blocksComplement y ρ →
        (fN (inl u, z) = fN (inr (k, t), z') ↔ e u = f k t ∧ z = z') := by
      intro u k t ht z z' hu
      rw [hFN k t ht]
      constructor
      · intro eq
        obtain ⟨s, hs, hp⟩ := hmeetF (x := (u, z)) (b := inr k) hu eq
        have hp' : ((z', ⟨t, ht⟩) : Circle × ((d '' ball 0 1)ᶜ : Set Torus)) = φd s := hp
        have h1 : z' = s.1 := (congrArg Prod.fst hp').trans (hφd s).1
        have h2 : t = d s.2 := (congrArg (fun q => (q.2 : Torus)) hp').trans (hφd s).2
        simp only [Prod.mk.injEq] at hs
        exact ⟨by rw [hs.1, h2, base.rim], hs.2.trans h1.symm⟩
      · rintro ⟨eq, rfl⟩
        obtain ⟨w, hw, rfl⟩ := base.meet k u (hsub hu) t ht eq
        obtain ⟨w, rfl⟩ : ∃ v : Circle, (v : ℂ) = w := ⟨⟨w, hw⟩, rfl⟩
        rw [base.rim] at eq
        obtain rfl := base.injOn (hsub hu) (hsub (hrimP _ w)) eq
        exact (H.surgeredMap_eq_filling hF (inr k) (z, w)).trans
          (congrArg (Fh k) (hφd' (z, w)))
    have hEiff : ∀ x ∈ Kb ×ˢ univ, ∀ x' ∈ Kb ×ˢ univ,
        gM x = gM x' ↔ E x.1 = E x'.1 ∧ x.2 = x'.2 := fun x hx x' hx' =>
      ⟨fun eq => Prod.ext_iff.1 (D.injOn ⟨hEmem _ hx.1, mem_univ _⟩ ⟨hEmem _ hx'.1, mem_univ _⟩ eq),
        fun ⟨h1, h2⟩ => congrArg D.trivialisation (Prod.ext h1 h2)⟩
    intro x hx x' hx'
    rw [hEiff x hx x' hx']
    obtain ⟨⟨b, z⟩, ⟨hb, -⟩⟩ := x, hx
    obtain ⟨⟨b', z'⟩, ⟨hb', -⟩⟩ := x', hx'
    rcases hb with ⟨u, hu, rfl⟩ | ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩ <;>
      rcases hb' with ⟨u', hu', rfl⟩ | ⟨⟨k', t'⟩, ⟨-, ht'⟩, rfl⟩
    · refine ⟨fun eq => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · have h := Prod.ext_iff.1 (H.injOn_surgeredMap hf (show (u, z) ∈ _ from ⟨hu, mem_univ _⟩)
          (show (u', z') ∈ _ from ⟨hu', mem_univ _⟩) eq)
        exact ⟨congrArg e h.1, h.2⟩
      · obtain rfl := base.injOn (hsub hu) (hsub hu') h1
        obtain rfl : z = z' := h2
        rfl
    · exact hseam u k' t' ht' z z' hu
    · rw [eq_comm, hseam u' k t ht z' z hu', @eq_comm _ z', @eq_comm _ (e u')]
      rfl
    · show fN _ = fN _ ↔ f k t = f k' t' ∧ z = z'
      rw [hFN k t ht, hFN k' t' ht']
      rcases eq_or_ne k k' with rfl | hk
      · rw [(hFh k).isClosedEmbedding.injective.eq_iff, Prod.mk.injEq, Subtype.mk.injEq,
          (base.injOn_torus k).eq_iff ht ht', and_comm]
      · exact iff_of_false
          (fun eq => disjoint_left.1 (hdisj (fun hc => hk (inr_injective hc)))
            (mem_range_self (f := F (inr k)) _) ⟨_, eq.symm⟩)
          fun ⟨eq, _⟩ => disjoint_left.1 (base.disjoint hk) ⟨t, ht, rfl⟩ ⟨t', ht', eq.symm⟩
  -- the filling of the image of the product
  have hrim : ∀ i (t : Torus), fN (inl ((y (inl i) + ρ * (t.2 : ℂ) : ℂ) : OnePoint ℂ), t.1) =
      Fc i (SolidTorus.boundaryMap ((A i).symm t)) := fun i t =>
    H.surgeredMap_eq_filling hF (inl i) t
  have hcl : IsClosed (fN '' (Kb ×ˢ univ)) :=
    ((hK.prod isCompact_univ).image_of_continuousOn hfNc).isClosed
  have hfill : IsDehnFillingBy
      (fun i (t : Torus) => (⟨fN (inl ((y (inl i) + ρ * (t.2 : ℂ) : ℂ) : OnePoint ℂ), t.1),
        mem_image_of_mem fN ⟨.inl ⟨_, hrimP _ _, rfl⟩, mem_univ _⟩⟩ : fN '' (Kb ×ˢ univ)))
      (fun i => Slope.ofCoprime (D.p i) (D.q i) (D.isCoprime i)) Subtype.val Fc := by
    have hbdry : ∀ i, Fc i '' SolidTorus.boundary = range fun t : Torus =>
        fN (inl ((y (inl i) + ρ * (t.2 : ℂ) : ℂ) : OnePoint ℂ), t.1) := fun i => by
      rw [SolidTorus.boundary, ← range_comp, ← (A i).symm.surjective.range_comp]
      exact congrArg range (funext fun t => (hrim i t).symm)
    refine
      { isEmbedding := fun i => ?_
        isClosedEmbedding := hcl.isClosedEmbedding_subtypeVal
        isClosedEmbedding_solidTorus := fun i => (hFc i).isClosedEmbedding
        disjoint := fun i i' hne => hdisj (fun hc => hne (inl_injective hc))
        union_eq_univ := ?_
        inter_eq := fun i => ?_
        image_torus := fun i => by rw [← range_comp]; exact (hbdry i).symm
        meridian_slope := fun i => ?_ }
    · refine IsEmbedding.codRestrict (IsClosedEmbedding.isEmbedding ?_) _ _
      simp only [hrim i]
      exact (hFc i).isClosedEmbedding.comp ((SolidTorus.continuous_boundaryMap.isClosedEmbedding
        SolidTorus.boundaryMap_injective).comp (A i).symm.isClosedEmbedding)
    · refine eq_univ_of_forall fun x => ?_
      rw [Subtype.range_coe]
      rcases (H.union_eq_univ hf hglue hF ▸ mem_univ x : x ∈ _ ∪ ⋃ b, range (F b)) with
        ⟨⟨u, z⟩, ⟨hu, -⟩, rfl⟩ | hx
      · exact .inl ⟨(inl u, z), ⟨.inl ⟨u, hu, rfl⟩, mem_univ _⟩, rfl⟩
      · obtain ⟨i | k, hx⟩ := mem_iUnion.1 hx
        · exact .inr (mem_iUnion.2 ⟨i, hx⟩)
        · obtain ⟨⟨z, t, ht⟩, rfl⟩ := hx
          exact .inl ⟨(inr (k, t), z), ⟨.inr ⟨_, ⟨mem_univ _, ht⟩, rfl⟩, mem_univ _⟩, hFN k t ht z⟩
    · rw [Subtype.range_coe]
      refine subset_antisymm ?_ (subset_inter ?_ (image_subset_range _ _))
      · rintro _ ⟨⟨⟨b, z⟩, ⟨hb, -⟩, rfl⟩, p, hp⟩
        rcases hb with ⟨u, hu, rfl⟩ | ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩
        · obtain ⟨s, -, rfl⟩ := hmeetF (b := inl i) hu hp.symm
          exact ⟨_, ⟨(A i).symm s, rfl⟩, hp⟩
        · exact absurd ⟨_, hp⟩ (disjoint_left.1 (hdisj (inr_ne_inl (a := i) (b := k)))
            ⟨_, (hFN k t ht z).symm⟩)
      · rw [hbdry i]
        rintro _ ⟨t, rfl⟩
        exact mem_image_of_mem fN ⟨.inl ⟨_, hrimP _ _, rfl⟩, mem_univ _⟩
    · convert hA i using 1
      ext t
      simp only [mem_preimage, Function.comp_apply]
      rw [hrim i]
      refine (Function.Injective.mem_set_image (f := Fc i ∘ SolidTorus.boundaryMap)
        ((hFc i).isClosedEmbedding.injective.comp SolidTorus.boundaryMap_injective)
        (a := (A i).symm t)).trans ?_
      exact ⟨fun hm => ⟨_, hm, (A i).apply_symm_apply t⟩, fun ⟨q, hq, hqe⟩ => by simpa [← hqe]⟩
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_fillings_of_fibres (hK.prod isCompact_univ) hfNc
    (D.continuousOn_trivialisation.comp
      ((hEc.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk continuous_snd.continuousOn)
      fun x hx => ⟨hEmem _ hx.1, mem_univ _⟩) hfib
    (e := fun i t => (inl ((y (inl i) + ρ * (t.2 : ℂ) : ℂ) : OnePoint ℂ), t.1))
    (fun i t => ⟨.inl ⟨_, hrimP _ _, rfl⟩, mem_univ _⟩) hfill hG
  exact ⟨Φ, fun u hu z => hΦ (inl u, z) ⟨.inl ⟨u, hu, rfl⟩, mem_univ _⟩⟩

end SeifertDecomposition

end Canon

end
