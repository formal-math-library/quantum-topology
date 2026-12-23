import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ClosedParity
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CutExpansion
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamReduction
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.UndottedFunctor

/-!
# Coloured surfaces are units times plain ones

Let a surface between markless diagrams be coloured, the ends false, and let `ω ^ 2 = -1`. Cut
along all seams, the true regions are closed, so a cut vanishes unless each has odd weight, and
all cuts that are left have one weight. So the surface is this weight times the surface without
seams that is connected in the same way; without dots, spanned and of genus zero that is a plain
cobordism known by connectedness and Euler characteristic.

## Main results

* `ClarkMorrisonWalker.ofSurface_eq_cutWeight_smul`;
* `ClarkMorrisonWalker.exists_unit_ofSurface_eq_plainSurface`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology Sum DisorientedSurface

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

variable (f : DisorientedSurface S T) (c : f.Seam → Bool)

/-- A region is true if one of its atoms is, the circles at the ends being false. -/
def IsTrueRegion (p : ComponentData (SurfaceAtom S T f.Seam)) : Prop :=
  ∃ a ∈ p.boundary, atomColour (fun _ => false) (fun _ => false) c a = true

/-- Every true region gets an odd genus plus number of dots from a choice of sides. -/
def IsOddChoice (σ : f.Seam → Bool) : Prop :=
  ∀ p ∈ f.regions, f.IsTrueRegion c p → ∃ g : ℕ,
    (f.cutPiece σ p).degree = 8 - 8 * (g : ℤ) ∧ Odd (g + (f.cutPiece σ p).dots)

variable {f c}

/-- A true region of a coloured surface is closed when cut. -/
theorem cutPiece_boundary_eq_empty
    (hc : ∀ R ∈ f.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour (fun _ => false) (fun _ => false) c a =
        atomColour (fun _ => false) (fun _ => false) c b)
    {p : ComponentData (SurfaceAtom S T f.Seam)} (hp : p ∈ f.regions)
    (ht : f.IsTrueRegion c p) (σ : f.Seam → Bool) : (f.cutPiece σ p).boundary = ∅ := by
  obtain ⟨a, ha, hat⟩ := ht
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have h := (hc p hp _ ((ComponentData.mem_comap_boundary _).1 hx) a ha).trans hat
  rcases x with x | x | x
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true h
  · exact x.1.elim

/-- The seams of which the side of the colour of the fringed one is chosen are the chosen sides on
true regions. -/
theorem sum_chosenSides_true
    (hc : ∀ R ∈ f.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour (fun _ => false) (fun _ => false) c a =
        atomColour (fun _ => false) (fun _ => false) c b)
    (σ : f.Seam → Bool) [DecidablePred (f.IsTrueRegion c)] :
    ((f.regions.filter (f.IsTrueRegion c)).map fun p => (f.chosenSides σ p).card).sum =
      (Finset.univ.filter fun z => σ z = c z).card := by
  have key : ∀ F : Multiset (ComponentData (SurfaceAtom S T f.Seam)),
      (F.map fun p => (f.chosenSides σ p).card).sum =
        ∑ z, F.countP fun p => inr (inr (z, σ z)) ∈ p.boundary := by
    intro F
    induction F using Multiset.induction with
    | empty => simp
    | cons p F ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      simp only [Multiset.countP_cons, Finset.sum_add_distrib, chosenSides, Finset.card_filter]
      exact Nat.add_comm _ _
  rw [key, Finset.card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Multiset.countP_filter]
  by_cases h : σ z = c z
  · rw [if_pos h, ← f.countP_eq_one (inr (inr (z, σ z)))]
    refine Multiset.countP_congr rfl fun p _ => propext ⟨And.left, fun hz => ⟨hz, _, hz, ?_⟩⟩
    simp only [atomColour, Sum.elim_inr]
    rw [h]
    cases c z <;> rfl
  · rw [if_neg h, Multiset.countP_eq_zero]
    rintro p hp ⟨hz, a, ha, hat⟩
    have := (hc p hp _ hz a ha).trans hat
    simp only [atomColour, Sum.elim_inr] at this
    cases hσ : σ z <;> cases hcz : c z <;> simp_all

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A weight of a choice is a constant times a sign for each seam whose side of the colour of the
fringed one is chosen. -/
theorem cutWeight_eq_mul_neg_one_pow (hω : (ω : R) ^ 2 = -1) (σ : f.Seam → Bool) :
    cutWeight ω σ = (∏ z, cond (c z) (-(ω : R)) ω) *
      (-1) ^ (Finset.univ.filter fun z => σ z = c z).card := by
  have hinv : ((ω⁻¹ : Rˣ) : R) = -(ω : R) := by
    apply ω.isUnit.mul_left_cancel
    rw [Units.mul_inv, mul_neg, ← sq, hω, neg_neg]
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib, cutWeight]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases σ z <;> cases c z <;> simp [hinv]

/-- Two choices that make all true regions odd have one weight. -/
theorem cutWeight_eq_of_isOddChoice (hω : (ω : R) ^ 2 = -1)
    (hc : ∀ R ∈ f.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour (fun _ => false) (fun _ => false) c a =
        atomColour (fun _ => false) (fun _ => false) c b)
    {σ σ' : f.Seam → Bool} (h : f.IsOddChoice c σ) (h' : f.IsOddChoice c σ') :
    cutWeight ω σ = (cutWeight ω σ' : R) := by
  classical
  rw [cutWeight_eq_mul_neg_one_pow (c := c) hω σ, cutWeight_eq_mul_neg_one_pow (c := c) hω σ']
  refine congrArg _ ?_
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (Finset.univ.filter _).card),
    ← sum_chosenSides_true hc σ, ← sum_chosenSides_true hc σ']
  refine congrArg _ ?_
  have key : ∀ F : Multiset (ComponentData (SurfaceAtom S T f.Seam)),
      (∀ p ∈ F, (f.chosenSides σ p).card % 2 = (f.chosenSides σ' p).card % 2) →
        (F.map fun p => (f.chosenSides σ p).card).sum % 2 =
          (F.map fun p => (f.chosenSides σ' p).card).sum % 2 := by
    intro F hF
    induction F using Multiset.induction with
    | empty => simp
    | cons p F ih =>
      have := ih fun q hq => hF q (Multiset.mem_cons_of_mem hq)
      have := hF p (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      omega
  refine key _ fun p hp => ?_
  obtain ⟨hp, ht⟩ := Multiset.mem_filter.1 hp
  obtain ⟨g, hg, hodd⟩ := h p hp ht
  obtain ⟨g', hg', hodd'⟩ := h' p hp ht
  simp only [cutPiece] at hg hg' hodd hodd'
  obtain rfl : g = g' := by omega
  rw [Nat.odd_iff] at hodd hodd'
  omega

end DisorientedSurface

variable [IsEmpty S.Mark] [IsEmpty T.Mark] {R : Type} [CommRing R] {ω : Rˣ}
  {rels : Set (DisorientedPicture R)} {f : DisorientedSurface S T}

/-- A cut that makes a true region even vanishes. -/
theorem ofSurface_cutAll_eq_zero (hrels : dottedNeckRelations R ω ⊆ rels) {c : f.Seam → Bool}
    (hc : ∀ R ∈ f.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour (fun _ => false) (fun _ => false) c a =
        atomColour (fun _ => false) (fun _ => false) c b)
    {σ : f.Seam → Bool} (h : ¬f.IsOddChoice c σ) :
    (DisorientedLocalCob.ofSurface (f.cutAll σ) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 := by
  simp only [IsOddChoice, not_forall, not_exists] at h
  obtain ⟨p, hp, ht, h⟩ := h
  obtain ⟨g, hg⟩ := f.exists_degree_eq_of_markless hp
  have he : (f.cutPiece σ p).boundary = ∅ := cutPiece_boundary_eq_empty hc hp ht σ
  have hd : (f.cutPiece σ p).degree = 8 - 8 * (g : ℤ) := by
    have := card_boundary_eq f p
    rw [show (p.comap (renameSeams (Empty.elim : Empty → f.Seam))).boundary = ∅ from he,
      Finset.card_empty, zero_add] at this
    simp only [cutPiece]
    rw [hg, ← this]
    ring
  refine ofSurface_eq_zero_of_closed hrels (g := g) (d := (f.cutPiece σ p).dots) ?_ ?_
  · exact Multiset.mem_map.2 ⟨p, hp, ComponentData.ext he hd rfl⟩
  · exact Nat.not_odd_iff_even.1 fun hodd => h g ⟨hd, hodd⟩

/-- A coloured surface is the weight of any odd choice times the sum of its cuts. -/
theorem ofSurface_eq_cutWeight_smul (hω : (ω : R) ^ 2 = -1)
    (hrels : dottedNeckRelations R ω ⊆ rels) {c : f.Seam → Bool}
    (hc : ∀ R ∈ f.regions, ∀ a ∈ R.boundary, ∀ b ∈ R.boundary,
      atomColour (fun _ => false) (fun _ => false) c a =
        atomColour (fun _ => false) (fun _ => false) c b)
    {σ : f.Seam → Bool} (hσ : f.IsOddChoice c σ) :
    (DisorientedLocalCob.ofSurface f :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      cutWeight ω σ • ∑ σ' : f.Seam → Bool, DisorientedLocalCob.ofSurface (f.cutAll σ') := by
  rw [(exists_forgetSeams (ω := ω) hrels _ f rfl).1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  by_cases h : f.IsOddChoice c σ'
  · rw [cutWeight_eq_of_isOddChoice hω hc h hσ]
  · rw [ofSurface_cutAll_eq_zero hrels hc h, smul_zero, smul_zero]

/-- A coloured surface is some unit times the sum of its cuts. -/
theorem exists_unit_ofSurface_eq_sum (hω : (ω : R) ^ 2 = -1)
    (hrels : dottedNeckRelations R ω ⊆ rels)
    (hf : f.IsColouredBy (fun _ => false) fun _ => false) :
    ∃ u : Rˣ, (DisorientedLocalCob.ofSurface f :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      (u : R) • ∑ σ : f.Seam → Bool, DisorientedLocalCob.ofSurface (f.cutAll σ) := by
  obtain ⟨c, hc, -, -⟩ := hf
  by_cases h : ∃ σ, f.IsOddChoice c σ
  · obtain ⟨σ, hσ⟩ := h
    obtain ⟨u, hu⟩ : IsUnit (cutWeight ω σ : R) :=
      IsUnit.prod_univ_iff.2 fun z => by cases σ z <;> exact Units.isUnit _
    exact ⟨u, hu ▸ ofSurface_eq_cutWeight_smul hω hrels hc hσ⟩
  · refine ⟨1, ?_⟩
    have h0 : ∀ σ, (DisorientedLocalCob.ofSurface (f.cutAll σ) :
        (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 :=
      fun σ => ofSurface_cutAll_eq_zero hrels hc fun hσ => h ⟨σ, hσ⟩
    rw [(exists_forgetSeams (ω := ω) hrels _ f rfl).1]
    simp [h0]

/-- A surface without seams and dots, spanned and connected as a cobordism of genus zero with the
same Euler characteristic, is that of the cobordism. -/
theorem isHomeomorphic_plainSurface_of_isLabelledBy {G : DisorientedSurface S T} [IsEmpty G.Seam]
    (hsp : G.Spans) (hud : G.IsUndotted)
    {g : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)}
    (hg : ∀ p ∈ g.components,
      p.boundary.Nonempty ∧ p.dots = 0 ∧ p.degree = 2 - (p.boundary.card : ℤ))
    (hlab : ∀ a b, G.IsLabelledBy a b ↔ (plainSurface g).IsLabelledBy a b)
    (hχ : G.eulerChar = g.degree) : G.IsHomeomorphic (plainSurface g) := by
  classical
  obtain ⟨g', hg'⟩ := exists_isHomeomorphic_plainSurface G
  have hne : ∀ p ∈ g'.components, p.boundary.Nonempty :=
    spans_plainSurface_iff.1 (hg'.spans hsp)
  have hdots : ∀ p ∈ g'.components, p.dots = 0 := fun p hp =>
    (hg'.isUndotted_iff.1 hud) _ (Multiset.mem_map_of_mem _ hp)
  have hlab' : ∀ a b, (plainSurface g').IsLabelledBy a b ↔ (plainSurface g).IsLabelledBy a b :=
    fun a b => ⟨fun h => (hlab a b).1 (hg'.symm.isLabelledBy h),
      fun h => hg'.isLabelledBy ((hlab a b).2 h)⟩
  have hsub : ∀ (g g' : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)),
      (∀ a b, (plainSurface g').IsLabelledBy a b → (plainSurface g).IsLabelledBy a b) →
      ∀ p ∈ g.components, ∀ q ∈ g'.components, ∀ x ∈ p.boundary, x ∈ q.boundary →
        p.boundary ⊆ q.boundary := by
    intro g g' h p hp q hq x hxp hxq y hy
    let a : S.Circle ⊕ S.Mark → Bool :=
      Sum.elim (fun i => decide (inl i ∈ q.boundary)) fun _ => false
    let b : T.Circle ⊕ T.Mark → Bool :=
      Sum.elim (fun i => decide (inr (inl i) ∈ q.boundary)) fun _ => false
    have hab : ∀ z, componentLabel a b z = decide (z ∈ q.boundary) := by
      rintro (z | z | z)
      exacts [rfl, rfl, z.elim0]
    have := isLabelledBy_plainSurface_iff.1 (h a b (isLabelledBy_plainSurface_iff.2
      fun r hr u hu v hv => ?_)) p hp x hxp y hy
    · rw [hab, hab, decide_eq_decide] at this
      exact this.1 hxq
    · rw [hab, hab, decide_eq_decide]
      exact ⟨fun e => g'.isSeparated.eq_of_mem hr hq hu e ▸ hv,
        fun e => g'.isSeparated.eq_of_mem hr hq hv e ▸ hu⟩
  let F := g'.components.map fun p => (⟨p.boundary, 2 - (p.boundary.card : ℤ), 0⟩ :
    ComponentData (Atom (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)))
  have hF : F = g.components := by
    refine eq_of_forall_mem (fun a => ?_) g.countP_eq_one (fun q hq => ?_)
      (fun p hp => (hg p hp).1) fun q hq => ?_
    · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      exact g'.countP_eq_one a
    all_goals obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.1 hq
    · exact hne p' hp'
    · obtain ⟨x, hx⟩ := hne p' hp'
      obtain ⟨p, hp, hxp⟩ := Multiset.countP_pos.1 (Nat.one_pos.trans_eq (g.countP_eq_one x).symm)
      obtain ⟨-, hd, hdeg⟩ := hg p hp
      have he : p'.boundary = p.boundary := Finset.Subset.antisymm
        (hsub g' g (fun a b => (hlab' a b).2) p' hp' p hp x hx hxp)
        (hsub g g' (fun a b => (hlab' a b).1) p hp p' hp' x hxp hx)
      exact (ComponentData.ext he (by rw [hdeg, ← he]) hd.symm :
        (⟨p'.boundary, 2 - (p'.boundary.card : ℤ), 0⟩ : ComponentData _) = p) ▸ hp
  have hsum : (g'.components.map fun p => 2 - (p.boundary.card : ℤ) - p.degree).sum = 0 := by
    have h₁ : (g'.components.map fun p => 2 - (p.boundary.card : ℤ) - p.degree).sum =
        (g.components.map ComponentData.degree).sum -
          (g'.components.map ComponentData.degree).sum := by
      rw [Multiset.sum_map_sub, ← hF, Multiset.map_map]
      rfl
    have h₂ : g'.degree = g.degree :=
      (eulerChar_plainSurface fun p hp => hdots p hp).symm.trans
        (hg'.eulerChar_eq.symm.trans hχ)
    have hd₁ : (g.components.map ComponentData.dots).sum = 0 := Multiset.sum_eq_zero fun d hd => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hd
      exact (hg p hp).2.1
    have hd₂ : (g'.components.map ComponentData.dots).sum = 0 :=
      Multiset.sum_eq_zero fun d hd => by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hd
        exact hdots p hp
    simp only [Cobordism.degree, hd₁, hd₂] at h₂
    rw [h₁]
    omega
  have hdeg : ∀ p ∈ g'.components, p.degree = 2 - (p.boundary.card : ℤ) := by
    intro p hp
    have hnn : ∀ q ∈ g'.components, 0 ≤ 2 - (q.boundary.card : ℤ) - q.degree := fun q hq => by
      obtain ⟨γ, hγ⟩ := (ComponentData.isSurface_zero_iff _).1 (g'.isSurface q hq)
      omega
    have hle := Multiset.single_le_sum (s := g'.components.map fun q =>
      2 - (q.boundary.card : ℤ) - q.degree) (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
        exact hnn q hq) _ (Multiset.mem_map_of_mem _ hp)
    rw [hsum] at hle
    have := hnn p hp
    omega
  refine hg'.trans (isHomeomorphic_plainSurface_of_eq (Cobordism.ext ?_))
  rw [← hF]
  refine ((Multiset.map_congr rfl fun p hp => ?_).trans (Multiset.map_id' _)).symm
  exact ComponentData.ext rfl (hdeg p hp).symm (hdots p hp).symm

/-- **The reduction**: at `ω ^ 2 = -1` a spanned coloured surface without dots is a unit times the
plain cobordism of genus zero that is connected as it is and has its Euler characteristic. -/
theorem exists_unit_ofSurface_eq_plainSurface (hω : (ω : R) ^ 2 = -1)
    (hrels : dottedNeckRelations R ω ⊆ rels) (hf : f.IsUndotted) (hsp : f.Spans)
    (hc : f.IsColouredBy (fun _ => false) fun _ => false)
    {g : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)}
    (hg : ∀ p ∈ g.components,
      p.boundary.Nonempty ∧ p.dots = 0 ∧ p.degree = 2 - (p.boundary.card : ℤ))
    (hlab : ∀ a b, f.IsLabelledBy a b ↔ ∀ p ∈ g.components, ∀ x ∈ p.boundary, ∀ y ∈ p.boundary,
      componentLabel a b x = componentLabel a b y)
    (hχ : f.eulerChar = g.degree) :
    ∃ u : Rˣ, (DisorientedLocalCob.ofSurface f :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      (u : R) • DisorientedLocalCob.ofSurface (plainSurface g) := by
  obtain ⟨u, hu⟩ := exists_unit_ofSurface_eq_sum hω hrels hc
  obtain ⟨G, hG, hsum, hGl, hGs, hGu, hGχ⟩ := (exists_forgetSeams (ω := ω) hrels _ f rfl).2
  refine ⟨u, hu.trans (congrArg ((u : R) • ·) (hsum.symm.trans (ofSurface_congr ?_)))⟩
  exact isHomeomorphic_plainSurface_of_isLabelledBy (hGs hsp) (hGu hf) hg
    (fun a b => (hGl a b).trans ((hlab a b).trans isLabelledBy_plainSurface_iff.symm))
    (hGχ.trans hχ)

end Canon.ClarkMorrisonWalker

end
