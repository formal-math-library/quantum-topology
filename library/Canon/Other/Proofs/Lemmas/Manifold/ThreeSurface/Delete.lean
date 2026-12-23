import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Labels after deleting the components of a surface inside a region

A component `C` of a surface is the frontier of a closed region on one side of it, into which the
region can be retracted up to homotopy of paths. Then `C` may be deleted together with everything
inside the region: the region takes the label of the other side of `C`.
-/

noncomputable section

open Set Filter Topology Path
open scoped unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}
  {act : FundamentalGroup M x₀ → V → V} {C K S : Set M} {c : C × ℝ → M}

/-- A continuous square with constant sides gives a homotopy of paths. -/
theorem homotopic_of_square {a b : M} {p q : Path a b} (G : I → I → M)
    (hG : Continuous fun z : I × I => G z.1 z.2) (h0 : ∀ t, G 0 t = p t) (h1 : ∀ t, G 1 t = q t)
    (ha : ∀ l, G l 0 = a) (hb : ∀ l, G l 1 = b) : p.Homotopic q :=
  ⟨{ toFun := fun z => G z.1 z.2
     continuous_toFun := hG
     map_zero_left := h0
     map_one_left := h1
     prop' := fun l z hz => by
      rcases hz with rfl | rfl
      · simp [ha l]
      · simp [hb l] }⟩

section Collar

variable (hc : IsOpenEmbedding c) (hc₀ : ∀ u : C, c (u, 0) = u)

include hc

/-- The segment of the collar over `u` from height `s` to height `r`. -/
def collarSegment (u : C) (s r : ℝ) : Path (c (u, s)) (c (u, r)) where
  toFun t := c (u, (1 - (t : ℝ)) * s + t * r)
  continuous_toFun := hc.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- A path in the collar with both ends above level zero is homotopic to one wholly above it. -/
theorem exists_homotopic_collar_pos {a b : M} (ha : a ∈ c '' (univ ×ˢ Ioi 0))
    (hb : b ∈ c '' (univ ×ˢ Ioi 0)) (ζ : Path a b) (hζ : ∀ t, ζ t ∈ range c) :
    ∃ ζ' : Path a b, (∀ t, ζ' t ∈ c '' (univ ×ˢ Ioi 0)) ∧ ζ.Homotopic ζ' := by
  choose z hzc using hζ
  have hzcont : Continuous z :=
      hc.continuous_iff.2 (by simpa [Function.comp_def, hzc] using ζ.continuous)
  obtain ⟨za, ⟨-, hza⟩, rfl⟩ := ha
  obtain ⟨zb, ⟨-, hzb⟩, rfl⟩ := hb
  have hz0 : z 0 = za := hc.injective (by rw [hzc, ζ.source])
  have hz1 : z 1 = zb := hc.injective (by rw [hzc, ζ.target])
  let f : I → I → ℝ := fun l t =>
    (1 - (l : ℝ)) * (z t).2 + l * ((1 - (t : ℝ)) * za.2 + t * zb.2)
  have hf : Continuous fun w : I × I => f w.1 w.2 := by
    have := hzcont.snd
    simp only [f]; fun_prop
  refine ⟨⟨⟨fun t => c ((z t).1, f 1 t), hc.continuous.comp
    (hzcont.fst.prodMk (hf.comp (by fun_prop : Continuous fun t : I => ((1 : I), t))))⟩,
    by simp [f, hz0], by simp [f, hz1]⟩, fun t => mem_image_of_mem c ⟨mem_univ _, ?_⟩, ?_⟩
  · show 0 < f 1 t
    have h0 : 0 ≤ (1 - (t : ℝ)) := sub_nonneg.2 t.2.2
    have hm : min za.2 zb.2 ≤ (1 - (t : ℝ)) * za.2 + t * zb.2 := by
      nlinarith [min_le_left za.2 zb.2, min_le_right za.2 zb.2, t.2.1, h0]
    simpa [f] using (lt_min hza hzb).trans_le hm
  · refine homotopic_of_square (fun l t => c ((z t).1, f l t))
      (hc.continuous.comp ((hzcont.fst.comp continuous_snd).prodMk hf)) (fun t => ?_)
      (fun t => rfl) (fun l => ?_) fun l => ?_
    · simp [f, hzc]
    · simp only [f, hz0, Icc.coe_zero]; congr 2; ring
    · simp only [f, hz1, Icc.coe_one]; congr 2; ring

include hc₀ in
/-- A path in the union of a closed region and the upper collar, with ends in the middle, is
homotopic to a path in the region, when the collar meets the region only at level zero and the
rest of the region is open. -/
theorem exists_homotopic_region (hK : IsClosed K) (hCK : C ⊆ K) (hW : IsOpen (K \ C))
    (hH : Disjoint (c '' (univ ×ˢ Ioi 0)) K) {a b : M} (ha : a ∈ C) (hb : b ∈ C) (ζ : Path a b)
    (hζ : ∀ t, ζ t ∈ K ∪ c '' (univ ×ˢ Ici 0)) :
    ∃ ζ' : Path a b, (∀ t, ζ' t ∈ K) ∧ ζ.Homotopic ζ' := by
  classical
  by_cases hC : Nonempty C
  swap
  · exact absurd ⟨⟨a, ha⟩⟩ hC
  set e := hc.toOpenPartialHomeomorph c
  have hR : c '' (univ ×ˢ Ici 0) ∩ K ⊆ C := by
    rintro _ ⟨⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩, hk⟩
    rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with rfl | hs
    · rw [hc₀]; exact u.2
    · exact absurd hk (disjoint_left.1 hH (mem_image_of_mem c ⟨mem_univ _, hs⟩))
  let G : I → I → M := fun l t => if ζ t ∈ K then ζ t
    else c ((e.symm (ζ t)).1, (1 - (l : ℝ)) * (e.symm (ζ t)).2)
  have hA : IsClosed {w : I × I | ζ w.2 ∈ K} := hK.preimage (ζ.continuous.comp continuous_snd)
  have hB : IsClosed {w : I × I | ζ w.2 ∈ c '' (univ ×ˢ Ici 0)} := by
    have : {w : I × I | ζ w.2 ∈ c '' (univ ×ˢ Ici 0)} = {w : I × I | ζ w.2 ∉ K \ C} := by
      ext w
      refine ⟨fun h h' => h'.2 (hR ⟨h, h'.1⟩), fun h => (hζ w.2).elim (fun hk => ?_) id⟩
      have hC' : ζ w.2 ∈ C := by_contra fun h' => h ⟨hk, h'⟩
      exact ⟨(⟨_, hC'⟩, 0), ⟨mem_univ _, mem_Ici.2 le_rfl⟩, hc₀ _⟩
    rw [this]
    exact isClosed_compl_iff.2 (hW.preimage (ζ.continuous.comp continuous_snd))
  have hmid : ∀ t (ht : ζ t ∈ C), e.symm (ζ t) = (⟨ζ t, ht⟩, 0) := by
    intro t ht
    have := e.left_inv (x := ((⟨ζ t, ht⟩ : C), (0 : ℝ))) (by simp [e])
    rwa [show e ((⟨ζ t, ht⟩ : C), (0 : ℝ)) = ζ t from hc₀ _] at this
  have htar : ∀ t, ζ t ∈ c '' (univ ×ˢ Ici 0) → ζ t ∈ e.target := by
    rintro t ⟨z, -, hz⟩
    simp [e, ← hz]
  have hright : ∀ t, ζ t ∈ c '' (univ ×ˢ Ici 0) → c (e.symm (ζ t)) = ζ t :=
    fun t ht => e.right_inv (htar t ht)
  have hGc : Continuous fun w : I × I => G w.1 w.2 := by
    rw [← continuousOn_univ]
    have : (univ : Set (I × I)) = {w | ζ w.2 ∈ K} ∪ {w | ζ w.2 ∈ c '' (univ ×ˢ Ici 0)} :=
      (eq_univ_of_forall fun w : I × I => hζ w.2).symm
    rw [this]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · refine ((ζ.continuous.comp continuous_snd).continuousOn).congr fun w hw => ?_
      simp only [G, Function.comp]
      exact if_pos hw
    · have he : ContinuousOn (fun w : I × I => e.symm (ζ w.2))
          {w | ζ w.2 ∈ c '' (univ ×ˢ Ici 0)} :=
        e.continuousOn_symm.comp (ζ.continuous.comp continuous_snd).continuousOn
          fun w hw => htar w.2 hw
      refine (hc.continuous.comp_continuousOn ((continuous_fst.comp_continuousOn he).prodMk
        ((by fun_prop : Continuous fun w : I × I => 1 - (w.1 : ℝ)).continuousOn.mul
          (continuous_snd.comp_continuousOn he)))).congr fun w hw => ?_
      simp only [G, Function.comp, Pi.mul_apply]
      split_ifs with h
      · rw [hmid _ (hR ⟨hw, h⟩)]
        simpa using (hc₀ ⟨ζ w.2, hR ⟨hw, h⟩⟩).symm
      · rfl
  refine ⟨⟨⟨fun t => G 1 t, hGc.comp (by fun_prop : Continuous fun t : I => ((1 : I), t))⟩,
    by simp [G, hCK ha], by simp [G, hCK hb]⟩, fun t => ?_, ?_⟩
  · show G 1 t ∈ K
    simp only [G]
    split_ifs with h
    · exact h
    · have : c ((e.symm (ζ t)).1, 0) ∈ K := by rw [hc₀]; exact hCK (Subtype.coe_prop _)
      simpa using this
  · refine homotopic_of_square G hGc (fun t => ?_) (fun t => rfl) (fun l => ?_) fun l => ?_
    · simp only [G]
      split_ifs with h
      · rfl
      · simpa using hright t ((hζ t).resolve_left h)
    · simp [G, hCK ha]
    · simp [G, hCK hb]

include hc₀ in
/-- If the upper collar misses the region and the lower collar lies in it, the label of the upper
side extends over the region. -/
theorem exists_labelling_of_upper (L : Labelling act Sᶜ)
    (hK : IsClosed K) (hS : IsClosed S) (hCK : C ⊆ K) (hW : IsOpen (K \ C))
    (hcS : range c ∩ S ⊆ C) (hup : Disjoint (c '' (univ ×ˢ Ioi 0)) K)
    (hdown : c '' (univ ×ˢ Iio 0) ⊆ K)
    (h₁ : ∀ x ∈ K, ∃ a ∈ C, ∃ η : Path x a, ∀ t, η t ∈ K)
    (h₂ : ∀ (a b : M), a ∈ C → b ∈ C → ∀ ζ : Path a b, (∀ t, ζ t ∈ K) →
      ∃ ζ' : Path a b, (∀ t, ζ' t ∈ C) ∧ ζ.Homotopic ζ') :
    ∃ L' : Labelling act (S \ K)ᶜ, ∀ (x : M) (hx' : x ∈ (S \ K)ᶜ) (hx : x ∈ Sᶜ), x ∉ K →
      ∀ p, L'.toFun x hx' p = L.toFun x hx p := by
  have hzero : ∀ z : C × ℝ, c z ∈ C → z.2 = 0 := fun z hz => by
    have := hc.injective (show c (⟨c z, hz⟩, 0) = c z from hc₀ _)
    rw [← this]
  have hpos : c '' (univ ×ˢ Ioi 0) ⊆ Sᶜ := by
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩ hzS
    exact (ne_of_gt hz) (hzero z (hcS ⟨mem_range_self z, hzS⟩))
  have hpi : c '' (univ ×ˢ Ioi 0) ⊆ c '' (univ ×ˢ Ici 0) :=
    image_mono (prod_mono Subset.rfl Ioi_subset_Ici_self)
  have hCi : C ⊆ c '' (univ ×ˢ Ici 0) :=
    fun x hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, mem_Ici.2 le_rfl⟩, hc₀ _⟩
  have hseg : ∀ (u : C) (s r : ℝ), 0 ≤ s → 0 ≤ r →
      ∀ t, collarSegment hc u s r t ∈ c '' (univ ×ˢ Ici 0) := fun u s r hs hr t =>
    mem_image_of_mem c ⟨mem_univ _, mem_Ici.2 (add_nonneg
      (mul_nonneg (sub_nonneg.2 t.2.2) hs) (mul_nonneg t.2.1 hr))⟩
  let L' : Labelling act (c '' (univ ×ˢ Ici 0)) := (L.restrict hpos).extend
    (by
      rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact ⟨c (z.1, 1), mem_image_of_mem c ⟨mem_univ _, mem_Ioi.2 one_pos⟩,
        collarSegment hc z.1 z.2 1, hseg z.1 z.2 1 hz zero_le_one⟩)
    fun a b ha hb ζ hζ => exists_homotopic_collar_pos hc ha hb ζ fun t =>
      image_subset_range _ _ (hζ t)
  have hL' : ∀ (x : M) (hx : x ∈ c '' (univ ×ˢ Ioi 0)) (p : Homotopic.Quotient x₀ x),
      L'.toFun x (hpi hx) p = L.toFun x (hpos hx) p := fun x hx p => by
    rw [Labelling.extend_apply _ _ _ (hpi hx) hx p (Path.refl x) fun _ => hpi hx,
      Homotopic.Quotient.mk_refl, Homotopic.Quotient.trans_refl]
    rfl
  let O := K ∪ c '' (univ ×ˢ Ici 0)
  let LO : Labelling act O := (L'.restrict hCi).extend
    (by
      rintro x (hx | ⟨z, ⟨-, hz⟩, rfl⟩)
      · obtain ⟨a, ha, η, hη⟩ := h₁ x hx
        exact ⟨a, ha, η, fun t => Or.inl (hη t)⟩
      · refine ⟨c (z.1, 0), by rw [hc₀]; exact z.1.2, collarSegment hc z.1 z.2 0,
          fun t => Or.inr (hseg z.1 z.2 0 hz le_rfl t)⟩)
    fun a b ha hb ζ hζ => by
      obtain ⟨ζ', hζ', h⟩ := exists_homotopic_region hc hc₀ hK hCK hW hup ha hb ζ hζ
      obtain ⟨ζ'', hζ'', h'⟩ := h₂ a b ha hb ζ' hζ'
      exact ⟨ζ'', hζ'', h.trans h'⟩
  have hO : IsOpen O := by
    have : O = (K \ C) ∪ range c := by
      ext x
      constructor
      · rintro (hx | ⟨z, -, rfl⟩)
        · by_cases hxC : x ∈ C
          · exact Or.inr ⟨_, hc₀ ⟨x, hxC⟩⟩
          · exact Or.inl ⟨hx, hxC⟩
        · exact Or.inr (mem_range_self z)
      · rintro (hx | ⟨z, rfl⟩)
        · exact Or.inl hx.1
        · rcases lt_or_ge z.2 0 with hz | hz
          · exact Or.inl (hdown (mem_image_of_mem c ⟨mem_univ _, hz⟩))
          · exact Or.inr (mem_image_of_mem c ⟨mem_univ _, hz⟩)
    rw [this]
    exact hW.union hc.isOpen_range
  have hagree : ∀ (x : M) (hxO : x ∈ O) (hxS : x ∈ Sᶜ), x ∉ K →
      ∀ p, LO.toFun x hxO p = L.toFun x hxS p := fun x hxO hxS hxK p => by
    obtain ⟨z, ⟨-, hz⟩, rfl⟩ := hxO.resolve_left hxK
    have hz' : c z ∈ c '' (univ ×ˢ Ioi 0) := by
      refine mem_image_of_mem c ⟨mem_univ _, (mem_Ici.1 hz).lt_of_ne fun h => hxK (hCK ?_)⟩
      rw [show z = (z.1, 0) from Prod.ext rfl h.symm, hc₀]
      exact z.1.2
    show LO.toFun (c z) hxO p = L.toFun (c z) _ p
    rw [← hL' _ hz' p,
      Labelling.extend_apply _ _ _ hxO (show c (z.1, 0) ∈ C by rw [hc₀]; exact z.1.2) p
        (collarSegment hc z.1 z.2 0) fun t => Or.inr (hseg z.1 z.2 0 hz le_rfl t)]
    exact L'.map_path (c z) (c (z.1, 0)) (hpi hz') (hCi (by rw [hc₀]; exact z.1.2)) p _
      (hseg z.1 z.2 0 hz le_rfl)
  refine ⟨(LO.union (L.restrict (W' := (K ∪ S)ᶜ) (compl_subset_compl.2 subset_union_right))
    hO (hK.union hS).isOpen_compl fun x hxO hx p =>
      hagree x hxO _ (fun h => hx (Or.inl h)) p).restrict fun x hx => ?_, fun x hx' hx hxK p => ?_⟩
  · by_cases hxK : x ∈ K
    · exact Or.inl (Or.inl hxK)
    · exact Or.inr fun h => h.elim hxK fun hxS => hx ⟨hxS, hxK⟩
  · simp only [Labelling.union, Labelling.restrict, Labelling.ofLocal]
    split_ifs with hxO
    · exact hagree x hxO hx hxK p
    · rfl

include hc₀ in
/-- A connected component of a surface with a collar bounds a closed region on one side of it, into
it the region retracts up to homotopy of paths: it may be deleted with what lies in the region. -/
theorem exists_labelling_of_region (L : Labelling act Sᶜ)
    (hK : IsClosed K) (hS : IsClosed S) (hCK : C ⊆ K) (hW : IsOpen (K \ C))
    (hcS : range c ∩ S ⊆ C) (hcl : C ⊆ closure (K \ C)) (hint : ¬ C ⊆ interior K)
    (hCconn : IsPreconnected C)
    (h₁ : ∀ x ∈ K, ∃ a ∈ C, ∃ η : Path x a, ∀ t, η t ∈ K)
    (h₂ : ∀ (a b : M), a ∈ C → b ∈ C → ∀ ζ : Path a b, (∀ t, ζ t ∈ K) →
      ∃ ζ' : Path a b, (∀ t, ζ' t ∈ C) ∧ ζ.Homotopic ζ') :
    ∃ L' : Labelling act (S \ K)ᶜ, ∀ (x : M) (hx' : x ∈ (S \ K)ᶜ) (hx : x ∈ Sᶜ), x ∉ K →
      ∀ p, L'.toFun x hx' p = L.toFun x hx p := by
  obtain ⟨u₀, hu₀, -⟩ := not_subset.1 hint
  have : PreconnectedSpace C := Subtype.preconnectedSpace hCconn
  have hside : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J →
      c '' (univ ×ˢ J) ⊆ K \ C ∨ c '' (univ ×ˢ J) ⊆ Kᶜ := fun J hJ h0 => by
    refine (isPreconnected_univ.prod hJ).image c hc.continuous.continuousOn
      |>.subset_or_subset hW hK.isOpen_compl (disjoint_left.2 fun x hx hx' => hx' hx.1) ?_
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
    by_cases hzK : c z ∈ K
    · refine Or.inl ⟨hzK, fun hzC => h0 ?_⟩
      have := hc.injective (show c (⟨c z, hzC⟩, 0) = c z from hc₀ _)
      rw [← this] at hz
      exact hz
    · exact Or.inr hzK
  have hcover : ∀ z : C × ℝ, c z ∈ C ∨ c z ∈ c '' (univ ×ˢ Ioi 0) ∨
      c z ∈ c '' (univ ×ˢ Iio 0) := fun z => by
    rcases lt_trichotomy z.2 0 with hz | hz | hz
    · exact Or.inr (Or.inr (mem_image_of_mem c ⟨mem_univ _, hz⟩))
    · exact Or.inl (by rw [show z = (z.1, 0) from Prod.ext rfl hz, hc₀]; exact z.1.2)
    · exact Or.inr (Or.inl (mem_image_of_mem c ⟨mem_univ _, hz⟩))
  rcases hside (Ioi 0) isPreconnected_Ioi (by simp) with hu | hu <;>
    rcases hside (Iio 0) isPreconnected_Iio (by simp) with hd | hd
  · refine absurd (fun x hx => mem_interior.2 ⟨range c, ?_, hc.isOpen_range,
      ⟨_, hc₀ ⟨x, hx⟩⟩⟩) hint
    rintro _ ⟨z, rfl⟩
    rcases hcover z with h | h | h
    exacts [hCK h, (hu h).1, (hd h).1]
  · -- the region is above: turn the collar over
    let n : C × ℝ ≃ₜ C × ℝ := (Homeomorph.refl C).prodCongr (Homeomorph.neg ℝ)
    refine exists_labelling_of_upper (c := c ∘ n) (hc.comp n.isOpenEmbedding)
      (fun u => by simp [n, hc₀]) L hK hS hCK hW ?_ ?_ ?_ h₁ h₂
    · rw [range_comp, n.surjective.range_eq, image_univ]; exact hcS
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, ⟨-, hz⟩, rfl⟩ hzK
      exact hd ⟨n z, ⟨mem_univ _, by simpa [n] using hz⟩, rfl⟩ hzK
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact (hu ⟨n z, ⟨mem_univ _, by simpa [n] using hz⟩, rfl⟩).1
  · exact exists_labelling_of_upper hc hc₀ L hK hS hCK hW hcS
      (disjoint_left.2 fun x hx => hu hx) (fun x hx => (hd hx).1) h₁ h₂
  · obtain ⟨x, hxr, hxW⟩ := mem_closure_iff.1 (hcl hu₀) _ hc.isOpen_range ⟨_, hc₀ ⟨u₀, hu₀⟩⟩
    obtain ⟨z, rfl⟩ := hxr
    rcases hcover z with h | h | h
    exacts [absurd h hxW.2, absurd hxW.1 (hu h), absurd hxW.1 (hd h)]

end Collar

end Canon
