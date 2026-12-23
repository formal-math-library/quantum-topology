/-
The value of a band through the class step.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.ClassStable
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.LiftedOrderings
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.VertexLink
import Canon.Lemmas.StringNet.Walk

/-!
# The value of a band through the class step

Two triangulated cobordisms from one surface, the second the first with its vertices renumbered
increasingly, have ends with one closure and one map.  So a band and the values of its functional
pass to the renumbered end, and with the stability under the steps a labelled triangulation with
a band passes its values to every triangulation that is the image of a disc with the same word
of labels on the rim and has the same points on the spine.

## Main results

* `exists_band_renumber`: bands and their functionals at a renumbered end.
* `hasBandValue_of_isotopic_class`: the class step for the value of a band, up to an isotopy.
* `hasBandValue_of_class`: the class step with the spine unmoved.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open Set TuraevViro.Surfaces
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open ShortProofs.TuraevViro (subsingleton_discClosure)
open DiscMoves

variable {n₀ n n' m m' : ℕ} {ι : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι → Fin n₀} {S₀ : DiscClosure K₀ P₀ v₀}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {S : DiscClosure K P v} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L' : PreAbstractSimplicialComplex (Fin m')} {Q' : Set (Fin 4 → Fin m')}
  (R : RelativeComplex S₀ S L Q) (R' : RelativeComplex S₀ S' L' Q') {φ : Fin n' → Fin n}
  {g : Fin m → Fin m'}

open Classical in
/-- A triangle of a renumbered end is positive exactly when its image is. -/
theorem mem_positive_iff_of_renumber (hφ : StrictMono φ) (hg : StrictMono g)
    (hK : ∀ s, s ∈ K'.faces ↔ s.image φ ∈ K.faces)
    (hL : ∀ s, s ∈ L'.faces ↔ ∃ t ∈ L.faces, t.image g = s)
    (hQ : ∀ u : Fin 4 → Fin m, Function.Injective u → Finset.univ.image u ∈ L.faces →
      (g ∘ u ∈ Q' ↔ u ∈ Q))
    (ht : ∀ i, R'.target i = g (R.target (φ i))) {t : Fin 3 → Fin n'} (hm : StrictMono t)
    (hf : Finset.univ.image t ∈ K'.faces) : t ∈ P' ↔ φ ∘ t ∈ P := by
  have hf' : Finset.univ.image (φ ∘ t) ∈ K.faces := by
    rw [← Finset.image_image]
    exact (hK _).1 hf
  obtain ⟨c, hc, hsub, hcc⟩ := exists_tetrahedron R.isManifold (R.image_target_mem _ hf')
  have hinj : Function.Injective (R.target ∘ φ ∘ t) :=
    R.target_strictMono.injective.comp (hφ.injective.comp hm.injective)
  have hcard : ((Finset.univ.image (φ ∘ t)).image R.target).card = 3 := by
    rw [Finset.image_image, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := c) (hcard.trans_lt (by omega))
  have hw' : w ∉ range (R.target ∘ φ ∘ t) := by
    rintro ⟨i, rfl⟩
    exact hwn (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hface : Finset.univ.image
      ![R.target (φ (t 0)), R.target (φ (t 1)), R.target (φ (t 2)), w] ∈ L.faces := by
    refine (L.isRelLowerSet_faces hc).2 (fun x hx => ?_) (Finset.univ_nonempty.image _)
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    induction i using Fin.lastCases with
    | last => exact hw
    | cast i =>
      refine hsub ?_
      rw [Finset.image_image]
      fin_cases i <;> exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  have hi : Function.Injective ![R.target (φ (t 0)), R.target (φ (t 1)), R.target (φ (t 2)), w] :=
    injective_vecCons R.target_strictMono (hφ.comp hm) hw'
  have h1 := R.target_orientation (φ ∘ t) w (hφ.comp hm) hf' hw' hface
  have himg : ![R'.target (t 0), R'.target (t 1), R'.target (t 2), g w] =
      g ∘ ![R.target (φ (t 0)), R.target (φ (t 1)), R.target (φ (t 2)), w] := by
    funext i
    fin_cases i <;> simp [ht]
  have hface' : Finset.univ.image ![R'.target (t 0), R'.target (t 1), R'.target (t 2), g w] ∈
      L'.faces :=
    (hL _).2 ⟨_, hface, by rw [himg, ← Finset.image_image]⟩
  have h2 := R'.target_orientation t (g w) hm hf
    (by
      rintro ⟨i, hi⟩
      exact hw' ⟨i, hg.injective (by simpa [ht] using hi)⟩) hface'
  rw [himg] at h2
  have := (h2.symm.trans ((hQ _ hi hface).trans h1))
  exact not_iff_not.1 this

/-- The marked vertices of a renumbered end. -/
theorem apply_marked_of_renumber (hg : StrictMono g)
    (hs : ∀ i, R'.source i = g (R.source i)) (ht : ∀ i, R'.target i = g (R.target (φ i)))
    (j : ι) : φ (v' j) = v j := by
  have head : ∀ {a : ℕ} {A : PreAbstractSimplicialComplex (Fin a)} {B : Set (Fin 3 → Fin a)}
      {x : ι → Fin a} (T : DiscClosure A B x), ∃ l,
        walk T.toMap (T.base.1 (Sum.inr j)) = T.discBase j :: l := fun T => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (walk_period_pos (M := T.toMap) (T.base.1 (Sum.inr j))).ne'
    exact ⟨_, by rw [walk, hk]; rfl⟩
  obtain ⟨l₀, h₀⟩ := head S₀
  obtain ⟨l, h⟩ := head S
  obtain ⟨l', h'⟩ := head S'
  have e := R.disc_sides j
  have e' := R'.disc_sides j
  rw [h₀, h] at e
  rw [h₀, h'] at e'
  simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at e e'
  have h1 := e.1.1
  have h2 := e'.1.1
  rw [S₀.vert_discBase, S.vert_discBase] at h1
  rw [S₀.vert_discBase, S'.vert_discBase, hs, ht] at h2
  exact R.target_strictMono.injective ((hg.injective h2).symm.trans h1)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι''] {σ : ι'' → ι}
  {V : Type*} {ρ : Fin n → V} {ΓV : Set (V × V)} {j : Rm → K.Dart}

omit [Fintype ι] in
open Classical in
/-- **Bands and their functionals at a renumbered end.** -/
theorem exists_band_renumber (hφ : StrictMono φ) (hφs : Function.Surjective φ) (hg : StrictMono g)
    (hgs : Function.Surjective g) (hK : ∀ s, s ∈ K'.faces ↔ s.image φ ∈ K.faces)
    (hL : ∀ s, s ∈ L'.faces ↔ ∃ t ∈ L.faces, t.image g = s)
    (hP : ∀ t, t ∈ P' ↔ φ ∘ t ∈ P)
    (hQ : ∀ u : Fin 4 → Fin m, Function.Injective u → Finset.univ.image u ∈ L.faces →
      (g ∘ u ∈ Q' ↔ u ∈ Q))
    (hs : ∀ i, R'.source i = g (R.source i)) (ht : ∀ i, R'.target i = g (R.target (φ i)))
    (hband : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) (labelledEdges K ρ ΓV) j
      fun i => Sum.inr (σ i))
    (hsph : hband.cutRim.IsCutSphere k C S.orientation S.base) :
    ∃ (j' : Rm → K'.Dart) (h' : IsBandIn Sh S'.toMap S'.orientation S'.base (S'.colours Y)
        (labelledEdges K' (ρ ∘ φ) ΓV) j' fun i => Sum.inr (σ i))
      (hs' : h'.cutRim.IsCutSphere k C S'.orientation S'.base),
      (∀ b, φ (j' b).1.1 = (j b).1.1 ∧ φ (j' b).1.2 = (j b).1.2) ∧
      ∀ gr θ, (h'.bandFunctional hs' gr θ r.1 D.1⁻¹).comp (R'.map k Y r D) =
        (hband.bandFunctional hsph gr θ r.1 D.1⁻¹).comp (R.map k Y r D) := by
  have hv : ∀ i, φ (v' i) = v i := apply_marked_of_renumber R R' hg hs ht
  obtain rfl : n' = n := le_antisymm (by simpa using Fintype.card_le_of_injective φ hφ.injective)
    (by simpa using Fintype.card_le_of_surjective φ hφs)
  obtain rfl : m = m' := le_antisymm (by simpa using Fintype.card_le_of_injective g hg.injective)
    (by simpa using Fintype.card_le_of_surjective g hgs)
  obtain rfl : φ = id := hφ.eq_id
  obtain rfl : g = id := hg.eq_id
  obtain rfl : K' = K := PreAbstractSimplicialComplex.ext (Set.ext fun s => by simpa using hK s)
  obtain rfl : P' = P := Set.ext fun t => by simpa using hP t
  obtain rfl : v' = v := funext fun i => by simpa using hv i
  obtain rfl : S' = S := subsingleton_discClosure.elim _ _
  obtain rfl : L' = L := PreAbstractSimplicialComplex.ext (Set.ext fun s => by simpa using hL s)
  obtain rfl : Q' = Q := Set.ext fun u => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hQ u (R'.isOrientation.1 u h).1 (R'.isOrientation.1 u h).2).1 h
    · exact (hQ u (R.isOrientation.1 u h).1 (R.isOrientation.1 u h).2).2 h
  obtain rfl : R' = R := by
    have e₁ : R'.source = R.source := funext hs
    have e₂ : R'.target = R.target := funext ht
    cases R
    cases R'
    cases e₁
    cases e₂
    rfl
  exact ⟨j, hband, hsph, fun b => ⟨rfl, rfl⟩, fun gr θ => rfl⟩

omit [Fintype ι] in
open Classical in
/-- The positive orderings of a renumbered surface are those with positive image. -/
theorem isPositiveOrdering_iff_of_renumber {N : ClosedOrientedManifold 1} {reversed : Bool}
    {p : ι → N.carrier} {S : BordismB (ClosedOrientedManifold.empty 1) N}
    {T T' : SurfaceTriangulation reversed S p}
    {φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices} (hφ : StrictMono φ)
    (hfaces : ∀ s, s ∈ T'.triangulation.faces ↔ s.image φ ∈ T.triangulation.faces)
    (h : ∀ t : Fin 3 → Fin T'.triangulation.numVertices, StrictMono t →
      Finset.univ.image t ∈ T'.triangulation.faces →
      (T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) t ↔
        T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) (φ ∘ t)))
    (s : Fin 3 → Fin T'.triangulation.numVertices) :
    T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s ↔
      T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) (φ ∘ s) := by
  set o := orientBy reversed S.orientation
  have himage : ∀ t : Fin 3 → Fin T'.triangulation.numVertices,
      Finset.univ.image t ∈ T'.triangulation.faces ↔
        Finset.univ.image (φ ∘ t) ∈ T.triangulation.faces := fun t => by
    rw [hfaces, Finset.image_image]
  by_cases hs : Function.Injective s
  swap
  · exact iff_of_false (fun h' => hs h'.1) fun h' => hs (Function.Injective.of_comp h'.1)
  by_cases hf : Finset.univ.image s ∈ T'.triangulation.faces
  swap
  · exact iff_of_false (fun h' => hf h'.2.1) fun h' => hf ((himage s).2 h'.2.1)
  let t := s ∘ Tuple.sort s
  have ht : StrictMono t :=
    (Tuple.monotone_sort s).strictMono_of_injective (hs.comp (Tuple.sort s).injective)
  have htf : Finset.univ.image t ∈ T'.triangulation.faces := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
    exact hf
  have key := h t ht htf
  -- a permuted ordering of either surface is positive when the sign and the ordering agree
  have perm : ∀ (U : SurfaceTriangulation reversed S p)
      (t : Fin 3 → Fin U.triangulation.numVertices) (π : Equiv.Perm (Fin 3)),
      Function.Injective t → Finset.univ.image t ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering o (t ∘ π) ↔
        (U.triangulation.IsPositiveOrdering o t ↔ Equiv.Perm.sign π = 1)) := fun U t π hti htF => by
    have hno : ∀ {u : Fin 3 → Fin U.triangulation.numVertices},
        U.triangulation.IsPositiveOrdering o u →
        ¬U.triangulation.IsPositiveOrdering (-o) u := fun {u} hu =>
      not_isPositiveOrderingOver_neg (fun x _ y _ e => e) hu
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;>
      rcases U.smooth.isPositiveOrderingOver_or_neg hti htF with h1 | h1
    · exact iff_of_true ((h1.comp_perm π).1 hπ) (iff_of_true h1 hπ)
    · refine iff_of_false (fun h' => hno h' ((h1.comp_perm π).1 hπ)) fun h' => hno (h'.2 hπ) h1
    · refine iff_of_false (fun h' => hno h' ((h1.comp_perm π).2 hπ)) fun h' => ?_
      exact absurd (h'.1 h1) (by rw [hπ]; decide)
    · refine iff_of_true ?_ (iff_of_false (fun h' => hno h' h1) (by rw [hπ]; decide))
      simpa [IsPositiveOrdering, Manifold.Orientation.neg_neg] using (h1.comp_perm π).2 hπ
  have e : s = t ∘ ⇑((Tuple.sort s)⁻¹ : Equiv.Perm (Fin 3)) := by
    funext i
    simp [t]
  rw [e, ← Function.comp_assoc φ t, perm T' t _ ht.injective htf,
    perm T (φ ∘ t) _ (hφ.injective.comp ht.injective) ((himage t).1 htf), key]

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation reversed S₀ p} {jV : Rm → V × V}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}

open Classical in
/-- **The class step for the value of a band, up to an isotopy.**  The isotopy `G₀` fixes the
circles and carries the points of the spine of `T` to those of `T₂`. -/
theorem hasBandValue_of_isotopic_class [LinearOrder V] [Infinite V] [PreconnectedSpace S.carrier]
    (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Function.Injective f)
    (hfd : ∀ z, Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {T T₂ : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    {ρ₂ : Fin T₂.triangulation.numVertices → V} (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    {U : Type*} [DecidableEq U] {w : List U} {Δ : Finset (Finset U)} (hd : Disc w Δ)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w Δ)
    (hΔ : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ Δ, s ⊆ t.image π)
    {U₂ : Type*} [Fintype U₂] [DecidableEq U₂] {w₂ : List U₂} {Δ₂ : Finset (Finset U₂)}
    (hd₂ : Disc w₂ Δ₂) {π₂ : U₂ → Fin T₂.triangulation.numVertices}
    (hπ₂ : IsImmersed π₂ w₂ Δ₂)
    (hΔ₂ : ∀ s, s ∈ T₂.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ Δ₂, s ⊆ t.image π₂)
    (hword : w.map (ρ ∘ π) = w₂.map (ρ₂ ∘ π₂))
    (hturn : ∀ a b c, (a, b) ∈ sides w₂ → (b, c) ∈ sides w₂ → π₂ a ≠ π₂ c)
    (hone : ∃ q ∈ sides w₂, ∀ q' ∈ sides w₂,
      ({π₂ q'.1, π₂ q'.2} : Finset (Fin T₂.triangulation.numVertices)) = {π₂ q.1, π₂ q.2} →
        q' = q)
    (hcirc : ∀ y, ∃ q ∈ sides w₂,
      S.outCollar (⟨0, le_rfl⟩, y) ∈ T₂.triangulation.simplex {π₂ q.1, π₂ q.2})
    {G₀ : unitInterval → S.carrier → S.carrier}
    (hG₀ : Continuous fun q : unitInterval × S.carrier => G₀ q.1 q.2)
    (hG₀b : ∀ t, Function.Bijective (G₀ t)) (hG₀0 : ∀ x, G₀ 0 x = x)
    (hG₀circ : ∀ t y, G₀ t (S.outCollar (⟨0, le_rfl⟩, y)) = S.outCollar (⟨0, le_rfl⟩, y))
    (hspine : ∀ a b a' b', ρ a = ρ₂ a' → ρ b = ρ₂ b' → ({ρ a, ρ b} : Finset V) ∈
        {e : Finset V | ∃ q ∈ sides (w₂.map (ρ₂ ∘ π₂)), e = {q.1, q.2}} →
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![a, b] z : _ → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hz' : (stdSimplex.map ![a', b'] z : _ → ℝ) ∈ T₂.triangulation.complex.stdRealization),
        G₀ 1 (T.triangulation.toHomeomorph ⟨_, hz⟩) = T₂.triangulation.toHomeomorph ⟨_, hz'⟩)
    (hΓV : ΓV ⊆ rimImage (ρ₂ ∘ π₂) w₂ ×ˢ rimImage (ρ₂ ∘ π₂) w₂)
    (h : HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T₂ ρ₂ := by
  obtain ⟨T₁, ρ₁, φ, ⟨j, hband, hs, hj, ⟨K⟩, hval⟩, hφ, hφs, hρφ, hfaces, hlift⟩ :=
    exists_repositioned_of_isotopic_reach (W := W) (Q := HasBandValue W T₀ Y r D Sh σ ΓV jV F₀)
      hf hfi hfd hρ hρ₂ hd hπ hΔ hd₂ hπ₂ hΔ₂ hword hturn hone hcirc
      hG₀ hG₀b hG₀0 hG₀circ hspine
      (isFlipStable_hasBandValue hD hT₀ hΓV) (isMergeStable_hasBandValue hD hT₀ hΓV) h
  obtain ⟨K', g, hg, hgs, hL, hQ, hsrc, htgt⟩ := hlift K
  have hpos := fun t hm hf =>
    mem_positive_iff_of_renumber K.relative K'.relative hφ hg hfaces hL hQ htgt (t := t) hm hf
  have hP := isPositiveOrdering_iff_of_renumber hφ hfaces hpos
  obtain ⟨j', h', hs', hlab, hF⟩ := exists_band_renumber K.relative K'.relative Y r D hφ hφs hg
    hgs hfaces hL hP hQ hsrc htgt hband hs
  obtain rfl : ρ₁ ∘ φ = ρ₂ := funext hρφ
  refine ⟨j', h', hs', fun b => ?_, ⟨K'⟩, fun K₂ gr θ => ?_⟩
  · rw [← hj b]
    exact Prod.ext (congrArg ρ₁ (hlab b).1) (congrArg ρ₁ (hlab b).2)
  · rw [TVInvariance.map_eq_map Y r D hD K₂ K', hF gr θ, hval K gr θ]

open Classical in
/-- **The class step for the value of a band.** -/
theorem hasBandValue_of_class [LinearOrder V] [Infinite V] [PreconnectedSpace S.carrier]
    (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Function.Injective f)
    (hfd : ∀ z, Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {T T₂ : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    {ρ₂ : Fin T₂.triangulation.numVertices → V} (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    {U : Type*} [DecidableEq U] {w : List U} {Δ : Finset (Finset U)} (hd : Disc w Δ)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w Δ)
    (hΔ : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ Δ, s ⊆ t.image π)
    {U₂ : Type*} [Fintype U₂] [DecidableEq U₂] {w₂ : List U₂} {Δ₂ : Finset (Finset U₂)}
    (hd₂ : Disc w₂ Δ₂) {π₂ : U₂ → Fin T₂.triangulation.numVertices}
    (hπ₂ : IsImmersed π₂ w₂ Δ₂)
    (hΔ₂ : ∀ s, s ∈ T₂.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ Δ₂, s ⊆ t.image π₂)
    (hword : w.map (ρ ∘ π) = w₂.map (ρ₂ ∘ π₂))
    (hturn : ∀ a b c, (a, b) ∈ sides w₂ → (b, c) ∈ sides w₂ → π₂ a ≠ π₂ c)
    (hone : ∃ q ∈ sides w₂, ∀ q' ∈ sides w₂,
      ({π₂ q'.1, π₂ q'.2} : Finset (Fin T₂.triangulation.numVertices)) = {π₂ q.1, π₂ q.2} →
        q' = q)
    (hcirc : ∀ y, ∃ q ∈ sides w₂,
      S.outCollar (⟨0, le_rfl⟩, y) ∈ T₂.triangulation.simplex {π₂ q.1, π₂ q.2})
    (hspine : SamePoints T.triangulation T₂.triangulation ρ ρ₂
      {e | ∃ q ∈ sides (w₂.map (ρ₂ ∘ π₂)), e = {q.1, q.2}})
    (hΓV : ΓV ⊆ rimImage (ρ₂ ∘ π₂) w₂ ×ˢ rimImage (ρ₂ ∘ π₂) w₂)
    (h : HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T₂ ρ₂ :=
  hasBandValue_of_isotopic_class Y r D hD hT₀ hf hfi hfd hρ hρ₂ hd hπ hΔ hd₂ hπ₂ hΔ₂ hword hturn
    hone hcirc (G₀ := fun _ x => x) continuous_snd (fun _ => Function.bijective_id) (fun _ => rfl)
    (fun _ _ => rfl) hspine hΓV h

end ShortProofs.TuraevViroExtended
