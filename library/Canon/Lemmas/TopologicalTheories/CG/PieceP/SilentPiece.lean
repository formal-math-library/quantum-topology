/-
The silent piece of a solution.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.TopologicalTheories.CG.Piece.Extension
import Canon.Lemmas.TopologicalTheories.CG.PieceP.BranchSheets
import Canon.Lemmas.TopologicalTheories.CG.PieceP.TowerPiece
import Canon.Lemmas.TopologicalTheories.CG.Seam.SilentPiece

/-!
# The piece of a solution is silent

Let a four-manifold with boundary carry a flat sphere, a cocycle with values in `ℤ/p^k` and, off
the sphere, an integral degree cocycle.  Off both it covers the interior of a trace off the trace
sphere, the part over the filling without the disc lies in the `n`-fold cyclic cover of the space
of a solution, the degree has a primitive on the infinite cyclic cover, and `d` turns of the
meridian lift to loops on which the pair is `(0, 1)`.  Off the zeros of one polynomial in the value
at the degree, the piece is silent at every character.

## Main results

* `FarTopology.CG.exists_isSilentPiece`: the polynomial.
-/

open CategoryTheory AlgebraicTopology Set Topology TopManifold Polynomial CassonGordon Knot
  CyclicCovering SingularSimplex
open Knot.CassonGordon (IsCocycleCover)
open Knot.CappedTube (Sphere₃)
open TopManifold.SolidTorusGluing
open scoped Polynomial Pointwise Manifold unitInterval
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.CG

variable {M Z W₁ E U₀ N P : Type} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
  [TopologicalSpace Z] [TopologicalSpace W₁] [T2Space W₁] [TopologicalSpace E] [AddAction ℤ E]
  [PathConnectedSpace E] [LocallyPathConnectedSpace E] [TopologicalSpace U₀] [T2Space U₀]
  [LocallyPathConnectedSpace U₀] [TopologicalSpace N] [TopologicalSpace P]
  [T2Space P] [CompactSpace P] {r : E → W₁} {J : Link (𝓡 3) Sphere₃ 1} {T : Tube J} {Q : Type}
  [TopologicalSpace Q] [CompactSpace Q] {eQ : C(Sphere₃, Q)} {D : Set Q}
  {kQ : Fin 1 × Circle → Sphere₃}

/-- **The piece of a solution is silent.** -/
theorem exists_isSilentPiece (hr : IsAddQuotientCoveringMap r ℤ) (p : ℕ) [Fact p.Prime]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W₁)) ≃+ ℤ))
    {d₂ : ℕ} (g : Fin d₂ → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W₁))
    (hg : ∀ x, ∃ c : Fin d₂ → ℤ, x = ∑ i, c i • g i)
    (hfg : ∀ {Y' X : Type} [TopologicalSpace Y'] [TopologicalSpace X] [AddAction ℤ X]
      {π : Y' → W₁}, IsCoveringMap π → (∀ w, (π ⁻¹' {w}).Finite) → ∀ {r' : X → Y'}
      (hr' : IsAddQuotientCoveringMap r' ℤ) (k : ℕ),
      (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))).IsShiftFG (shiftHom (deck hr' 1) k))
    {O₁ : singularChain W₁ 4 → W₁ → Prop} (hO₁ : IsOrientation O₁)
    {m : ℕ} (hm : 3 ≤ m) {i : C(M, Z)} (hi : IsSolution m i)
    (f : C(↥(manifoldInterior 4 Z), W₁)) (hf : IsOpenEmbedding f)
    (hd₂ : d₂ ≤ Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Z)))
    {n : ℕ} (hn : n ≠ 0) {q₀ : C(E, U₀)} (hq₀ : IsLocalHomeomorph q₀)
    (hq₀s : Function.Surjective q₀)
    (hq₀f : ∀ e e', q₀ e = q₀ e' ↔ ∃ k : ℤ, ((n : ℤ) * k) +ᵥ e = e')
    {π₁ : U₀ → W₁} (hπ₁ : IsCoveringMap π₁) (hπ₁c : IsClosedMap π₁)
    (hπ₁f : ∀ w, (π₁ ⁻¹' {w}).Finite)
    {iN : C(N, P)} {S : Set P} (e₀ : C(U₀, ↥(range iN ∪ S)ᶜ)) (he₀ : IsOpenEmbedding e₀)
    (k : ℕ) [NeZero (p ^ k)] {aA : singularCochain P (ZMod (p ^ k)) 1}
    (haA : aA ∈ singularCocyclesB ℤ P (ZMod (p ^ k)) 1)
    (hloc : ∀ u, ∃ V ∈ 𝓝 u, ∃ φ : P → ZMod (p ^ k), ∀ e : (TopCat.toSSet.obj (TopCat.of P)).obj
      (Opposite.op (SimplexCategory.mk 1)), (∀ s, toMap e s ∈ V) →
        aA e = φ (toMap e (stdSimplex.vertex 1)) - φ (toMap e (stdSimplex.vertex 0)))
    (dS : singularCochain ↥Sᶜ ℤ 1) (bd : E → ℤ)
    (hbd : ∀ e, bd (toMap e (stdSimplex.vertex 0)) + dS (singularSimplexMap 1
      (((offInclusion iN S).comp e₀).comp q₀) e) = bd (toMap e (stdSimplex.vertex 1)))
    (hbdv : ∀ e, bd ((n : ℤ) +ᵥ e) = 1 + bd e)
    (hiN : IsClosed (range iN)) (hS : IsClosed S) (hdisj : Disjoint S (range iN))
    (hflatS : ∀ x ∈ S, HasFlatChartAt 4 2 S x) {s₀ : P} (hs₀ : s₀ ∈ S) {g₀ : ℝ × ℝ → P}
    (hg₀ : IsEmbedding g₀) (hg₀S : range g₀ = S \ {s₀})
    (hQ : IsTopologicalManifold 4 Q) (heQ : IsEmbedding eQ) (hebQ : range eQ = boundary 4 Q)
    (hD : IsSliceDisc D (eQ '' range kQ)) (hkQ : ∀ i t, kQ (i, Circle.exp t) = J i t)
    {θ : ↥(range iN ∪ S)ᶜ → ↥(traceInterior T eQ D)} (hθ : IsCoveringMap θ) (hθc : IsClosedMap θ)
    (hθf : ∀ w, (θ ⁻¹' {w}).Finite) (hθe : θ ⁻¹' traceDiscPart T eQ D ⊆ range e₀)
    (dturn : ℤ) (p₀ : PuncturedHandle)
    (hmer : ∀ (x y : ↥(range iN ∪ S)ᶜ) (γ : Path x y),
      (∀ s, (θ (γ s) : Glued (eQ ∘ T.circleTubeMap) handleTorus) =
        inrMap _ _ (handleTurn dturn (s, p₀)).1) →
      x = y ∧ aA (ofPath (γ.map (subsetInclusion (range iN ∪ S)ᶜ).continuous)) = 0 ∧
        dS (ofPath (γ.map (offInclusion iN S).continuous)) = 1)
    (OP : singularChain ↥(range iN ∪ S)ᶜ 4 → ↥(range iN ∪ S)ᶜ → Prop) :
    ∃ Pl : ℂ[X], Pl ≠ 0 ∧ ∀ (L : ℕ) [NeZero L]
      (χc : Multiplicative (ZMod (p ^ k) × ZMod L) →* Circle),
      Pl.eval (χc (Multiplicative.ofAdd (0, 1)) : ℂ) ≠ 0 →
      IsSilentPiece iN S aA (fun e => (dS e : ZMod L)) OP χc := by
  let j : C(U₀, P) := (subsetInclusion (range iN ∪ S)ᶜ).comp e₀
  obtain ⟨Pl, hPl, hpiece⟩ := exists_towerPiece hr p h₁ g hg hfg hO₁ hm hi f hf hd₂ hn hq₀ hq₀s hq₀f
    hπ₁ hπ₁c hπ₁f k (a := fun e => aA (singularSimplexMap 1 j e))
    (singularCocycleMap ℤ (ZMod (p ^ k)) 1 j ⟨aA, haA⟩).2 fun u => by
      obtain ⟨V, hV, φ, hφ⟩ := hloc (j u)
      refine ⟨j ⁻¹' V, j.continuous.continuousAt.preimage_mem_nhds hV, fun x => φ (j x),
        fun τ hτ => ?_⟩
      rw [hφ _ fun s => by rw [toMap_singularSimplexMap]; exact hτ s]
      simp [toMap_singularSimplexMap]
  refine ⟨Pl * (Polynomial.X ^ 2 - Polynomial.C 1),
    mul_ne_zero hPl (Polynomial.X_pow_sub_C_ne_zero two_pos 1), fun L _ χc hχ => ?_⟩
  rw [eval_mul, mul_ne_zero_iff, eval_sub, eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_ne_zero] at hχ
  intro Y _ _ _ _ _ OY hOY hgO V hV hinv π hπi hπG hπfib hπK hπfix hπS E' _ _ _ _ q b hb hq hqt hbt
    ι hι hιs hιO hιr hιπ w hw hw'
  have hinvV : ∀ c : Multiplicative (ZMod (p ^ k) × ZMod L), ∀ y ∈ V, c • y ∈ V := fun c y hy =>
    hinv c ▸ smul_mem_smul_set hy
  have hιV : ι '' (q ⁻¹' range e₀) ⊆ V := (image_subset_range _ _).trans
    (hιr.le.trans (Subtype.coe_image_subset _ _))
  refine hpiece L (fun e => dS (singularSimplexMap 1 ((offInclusion iN S).comp e₀) e)) bd
    (fun e => by rw [← Knot.CassonGordon.singularSimplexMap_comp]; exact hbd e) hbdv Y E' _ OY hOY
    hgO V hV hinvV e₀ he₀ _ (fun _ => 0) (fun e => ?_) q b
    hb hq hqt hbt ι hι hιs hιV χc hχ.1 ?_ hw hw'
  · simp only [sub_zero, add_zero, j, Knot.CassonGordon.singularSimplexMap_comp]
  intro c hc hvan
  -- the projection of the cover to the trace
  have hqs : Function.Surjective q := fun x => ⟨_, (hb.exists_point x 0).choose_spec.1⟩
  have hqG : IsQuotientCoveringMap q (Multiplicative (ZMod (p ^ k) × ZMod L)) :=
    { toIsQuotientMap := hq.isLocalHomeomorph.isOpenMap.isQuotientMap q.continuous hqs
      continuous_const_smul := continuous_const_smul
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => ⟨fun h => ⟨Multiplicative.ofAdd (b e₁ - b e₂),
        hb.eq_of_eq (by rw [hqt, h]) (by rw [hbt, toAdd_ofAdd, sub_add_cancel])⟩,
        fun ⟨_, h⟩ => h ▸ hqt _ _⟩
      disjoint := fun e => by
        obtain ⟨U, hU, hUe⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1
          hq.isLocalHomeomorph e
        refine ⟨U, hU, fun c ⟨_, ⟨z, hz, rfl⟩, hz'⟩ => ?_⟩
        have h : c • z = z := congrArg Subtype.val
          (hUe.injective (show q (⟨c • z, hz'⟩ : ↥U).1 = q (⟨z, hz⟩ : ↥U).1 from hqt c z))
        have h' := congrArg b h
        rw [hbt, add_eq_right] at h'
        exact Multiplicative.toAdd.injective h' }
  have hθq : IsCoveringMap (θ ∘ q) := isCoveringMap_iff_isCoveringMapOn_univ.2
    ((hθc.comp hqG.isClosedMap_of_finite).isCoveringMapOn_of_isLocalHomeomorphOn
      (fun w _ => by
        rw [preimage_comp]
        exact (hθf w).preimage' fun x _ => by
          rcases (q ⁻¹' {x}).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
          · simp [h0]
          · exact (finite_range fun c : Multiplicative (ZMod (p ^ k) × ZMod L) => c • z).subset
              fun z' hz' => hqG.apply_eq_iff_mem_orbit.1 (hz'.trans hz.symm))
      (hθ.isLocalHomeomorph.comp hq.isLocalHomeomorph).isLocalHomeomorphOn)
  let hom := hι.isEmbedding.toHomeomorph
  have hhom : ∀ u : ↥(range ι), ι (hom.symm u) = u := fun u =>
    congrArg Subtype.val (hom.apply_symm_apply u)
  set t : Multiplicative (ZMod (p ^ k) × ZMod L) := Multiplicative.ofAdd (0, 1)
  have hmaps : MapsTo (t • ·) (range ι) (range ι) := by
    rintro _ ⟨e, rfl⟩
    exact ⟨t • e, hιs t e⟩
  obtain ⟨pts, κ, _, f, hp₁, hp₂, hp₃, hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hrest⟩ :=
    exists_branchSheets hiN hS hdisj hflatS hinvV π hπi hπG hπfib hπK
      (fun x hx => by
        obtain ⟨e, he⟩ := hqs ⟨x, hx⟩
        have hm : ι e ∈ V := (hιr.le.trans (Subtype.coe_image_subset _ _)) (mem_range_self e)
        exact ⟨⟨ι e, hm⟩, (hιπ e hm).trans (congrArg Subtype.val he)⟩)
      (fun c y y' _ hy' h => (hπfix c y').2 (((hπfix c y).1 h).imp_right fun h => ⟨hy', h.2⟩))
      t (fun y hy => (hπfix t y).2 (Or.inr ⟨hy, rfl⟩)) hπS hs₀ hg₀ hg₀S
  rw [← hιr] at hrest
  have hsub : ι '' (q ⁻¹' range e₀) ⊆ (V \ ↑pts) \ ⋃ i, range (f i) :=
    hrest ▸ image_subset_range _ _
  refine sum_character_eq_zero_of_sheets hV hinvV (V := ι '' (q ⁻¹' range e₀)) ?_ t pts hp₁ hp₂
    hp₃ f hf₁ hf₂ hf₃ hf₄ hf₅ hf₆ hsub (hrest ▸ hmaps) ?_ χc hχ.2 c hc hvan
  · rintro c' _ ⟨e, he, rfl⟩
    exact ⟨c' • e, show q (c' • e) ∈ range e₀ by rw [hqt]; exact he, hιs c' e⟩
  · revert hsub
    generalize hrest ▸ hmaps = hm
    revert hm
    rw [hrest]
    intro hm hsub
    refine exists_sub_one_sub_one_mem_range_trace hQ heQ hebQ hD hkQ hsub
      (hθq.comp_homeomorph hom.symm) t hm (fun u => ?_) dturn p₀ (fun γ hγ => ?_) (fun u hu => ?_)
    · have h : hom.symm ⟨t • (u : Y), hm u.2⟩ = t • hom.symm u :=
        hι.injective (by rw [hhom, hιs, hhom])
      show θ (q _) = θ (q _)
      rw [h, hqt]
    · let Γ : Path (hom.symm (γ 0)) (hom.symm (γ 1)) :=
        ⟨⟨fun s => hom.symm (γ s), hom.symm.continuous.comp γ.continuous⟩, rfl, rfl⟩
      obtain ⟨hxy, ha0, hd1⟩ := hmer _ _ (Γ.map q.continuous) hγ
      have h := hb.value_add Γ
      have h' : hom.symm (γ 1) = t • hom.symm (γ 0) := hb.eq_of_eq (by rw [hqt, hxy]) (by
        rw [hbt, ← h, toAdd_ofAdd, add_comm (b _)]
        congr 1
        refine Prod.ext (Eq.trans ?_ ha0) (Eq.trans ?_ ((congrArg _ hd1).trans Int.cast_one))
        · exact congrArg aA (toSSet_map_ofPath _ _)
        · exact congrArg (fun z => (dS z : ZMod L)) (toSSet_map_ofPath _ _))
      rw [← hhom (γ 1), h', hιs, hhom]
    · exact ⟨hom.symm u, hθe hu, hhom u⟩

end FarTopology.CG

end
