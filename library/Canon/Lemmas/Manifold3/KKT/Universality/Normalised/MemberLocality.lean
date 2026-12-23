/-
The extended forms and the carried direction maps are local in the members.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.FamilyPieces
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedExtension
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PairTransport
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PushDirection

/-!
# Locality in the members

The identifications of the pieces of two subfamilies in the same state are those of the manifold
at old points.  So forms on separated pairs which continue local forms over the new cores are
carried into each other, by density, and so are carried direction maps, as the end field sees
only points off all supports.

## Main results

* `Manifold3.KKT.GluedFamily.extension_change`: the extended forms.
* `Manifold3.KKT.GluedFamily.pushDirection_change`: the direction maps.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.GluedFamily

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {O : Fin d → Set M.carrier}
  (P : GluedFamily κ O)

section

variable {s t : Finset (Fin d)} {o : Option (Fin d)} (h : SameState o s t)

/-- An old point where the identification is defined comes from a point of the open set which is
off the cores of both subfamilies and goes to its image. -/
theorem exists_old_of_mem_source {x : (P.manifold s).carrier}
    (hx : x ∈ (P.change s t o h).source) (hxo : x ∈ (P.gluing s).oldImage) :
    ∃ a ∈ P.placeOpen o, a ∉ coresOn (memberTubes κ) (memberSet S s) ∧
      a ∉ coresOn (memberTubes κ) (memberSet S t) ∧ (P.gluing s).map a = x ∧
      P.change s t o h x = (P.gluing t).map a ∧
      ∀ v : E₃, mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x
        (mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map a v) = mfderiv (𝓡 3) (𝓡 3) (P.gluing t).map a v := by
  rcases hx with ⟨a, ⟨haO, ha⟩, rfl⟩ | ⟨c, hc, -, θ, rfl⟩
  · refine ⟨a, haO, ha, ParallelGluing.notMem_coresOn_of_disjoint (P.disjoint_coresOn h) haO ha,
      rfl, (P.gluing s).transfer_map (P.gluing t) ha, fun v => ?_⟩
    have hg : (P.change s t o h ∘ (P.gluing s).map) =ᶠ[𝓝 a] (P.gluing t).map :=
      eventually_of_mem ((P.gluing s).isClosed_cores.isOpen_compl.mem_nhds ha)
        fun z hz => (P.gluing s).transfer_map (P.gluing t) hz
    have hF : MDifferentiableAt (𝓡 3) (𝓡 3) (P.change s t o h) ((P.gluing s).map a) :=
      ((P.change s t o h).contMDiffOn_toFun.contMDiffAt ((P.change s t o h).open_source.mem_nhds
        ((P.gluing s).map_mem_piece haO ha))).mdifferentiableAt (by simp)
    rw [← hg.mfderiv_eq, mfderiv_comp a hF
      (((P.gluing s).contMDiffAt_map ha).mdifferentiableAt (by simp))]
    rfl
  · exact absurd hxo ((P.gluing s).tube_notMem c hc θ)

/-- A new core where the identification is defined goes to a new core. -/
theorem change_notMem_oldImage {x : (P.manifold s).carrier} (hx : x ∈ (P.change s t o h).source)
    (hxo : x ∉ (P.gluing s).oldImage) : P.change s t o h x ∉ (P.gluing t).oldImage := by
  rcases hx with ⟨a, ⟨-, ha⟩, rfl⟩ | ⟨c, hc, hcO, θ, rfl⟩
  · exact absurd (mem_image_of_mem _ ha) hxo
  · have hc' := ParallelGluing.mem_of_subset_of_disjoint (P.disjoint_coresOn h) hc hcO
    show (P.gluing s).transfer (P.gluing t) _ ∉ _
    rw [(P.gluing s).transfer_core (P.gluing t) hc hc']
    exact (P.gluing t).tube_notMem c hc' θ

/-- The end field is carried into the end field. -/
theorem invertedEndField_change {e : E₃ → M.carrier} {r : ℝ}
    (hendW : ∀ s, IsEndParametrisation (P.manifold s).orientation ((P.gluing s).map ∘ e))
    (heK : ∀ i w, e w ∉ P.support i) {x : (P.manifold s).carrier}
    (hx : x ∈ (P.change s t o h).source) :
    invertedEndField ((P.gluing t).map ∘ e) r (P.change s t o h x) =
      invertedEndField ((P.gluing s).map ∘ e) r x := by
  have hec : ∀ (u : Finset (Fin d)) (w : E₃), e w ∉ coresOn (memberTubes κ) (memberSet S u) :=
    fun u w hw => by
      obtain ⟨c, -, θ, hθ⟩ := mem_coresOn.1 hw
      exact heK c.1 w (hθ ▸ P.tube_mem c θ 0 (by simp))
  by_cases hxo : x ∈ (P.gluing s).oldImage
  · obtain ⟨a, -, ha, ha', rfl, hfa, -⟩ := P.exists_old_of_mem_source h hx hxo
    rw [hfa]
    by_cases hae : a ∈ e '' Metric.ball 0 1
    · obtain ⟨w, hw, rfl⟩ := hae
      exact ((hendW t).endExtension_apply (cutInversion r) hw).trans
        ((hendW s).endExtension_apply (cutInversion r) hw).symm
    · have hno : ∀ (u : Finset (Fin d)), a ∉ coresOn (memberTubes κ) (memberSet S u) →
          (P.gluing u).map a ∉ ((P.gluing u).map ∘ e) '' Metric.ball 0 1 := by
        rintro u hau ⟨w, hw, he⟩
        exact hae ⟨w, hw, (P.gluing u).injOn_map (hec u w) hau he⟩
      rw [invertedEndField, invertedEndField, endExtension, endExtension, if_neg (hno t ha'),
        if_neg (hno s ha)]
  · have hno : ∀ (u : Finset (Fin d)) {z : (P.manifold u).carrier}, z ∉ (P.gluing u).oldImage →
        z ∉ ((P.gluing u).map ∘ e) '' Metric.ball 0 1 := by
      rintro u z hz ⟨w, -, rfl⟩
      exact hz (mem_image_of_mem _ (hec u w))
    rw [invertedEndField, invertedEndField, endExtension, endExtension,
      if_neg (hno t (P.change_notMem_oldImage h hx hxo)), if_neg (hno s hxo)]

end

/-- Forms which extend a family of local forms over the new cores are carried into each other. -/
theorem extension_change {p : M.carrier} {ρ : ℝ}
    {α : Finset (Fin d) → (q : M.carrier × M.carrier) → TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ∀ s t (q : M.carrier × M.carrier), q.1 ≠ q.2 →
      (∀ i, (i ∈ s ↔ i ∈ t) ∨ (q.1 ∉ P.support i ∧ q.2 ∉ P.support i)) → α s q = α t q)
    {θ : ∀ s, (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace I₂ q [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : ∀ s, IsSmoothFormOn I₂ ((P.gluing s).separatedPairs p ρ) (θ s))
    (hθe : ∀ s, ∀ q ∈ (P.gluing s).separatedPairs p ρ, q.1 ∈ (P.gluing s).oldImage →
      q.2 ∈ (P.gluing s).oldImage → θ s q = (P.gluing s).pushPairs (α s) q)
    {s t : Finset (Fin d)} {o o' : Option (Fin d)} (h : SameState o s t) (h' : SameState o' s t)
    {x y : (P.manifold s).carrier} (hx : x ∈ (P.change s t o h).source)
    (hy : y ∈ (P.change s t o' h').source) (hxy : (x, y) ∈ (P.gluing s).separatedPairs p ρ)
    (hxy' : (P.change s t o h x, P.change s t o' h' y) ∈ (P.gluing t).separatedPairs p ρ)
    (A B : E₃ × E₃) :
    θ t (P.change s t o h x, P.change s t o' h' y)
      ![(mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x A.1,
          mfderiv (𝓡 3) (𝓡 3) (P.change s t o' h') y A.2),
        (mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x B.1,
          mfderiv (𝓡 3) (𝓡 3) (P.change s t o' h') y B.2)] =
      θ s (x, y) ![A, B] := by
  set f := P.change s t o h
  set g := P.change s t o' h'
  set W := f.source ×ˢ g.source with hW
  have hfg : ∀ q ∈ W, ContMDiffAt I₂ I₂ ∞ (Prod.map f g) q := fun q hq =>
    (f.contMDiffOn_toFun.contMDiffAt (f.open_source.mem_nhds hq.1)).prodMap'
      (g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds hq.2))
  set V := W ∩ (P.gluing s).separatedPairs p ρ ∩
    Prod.map f g ⁻¹' (P.gluing t).separatedPairs p ρ with hV
  have hsep : ∀ u : Finset (Fin d), IsOpen ((P.gluing u).separatedPairs p ρ) := fun u =>
    (P.gluing u).isOpen_separatedPairs (Set.toFinite _) p ρ
  have hVo : IsOpen V := by
    refine ContinuousOn.isOpen_inter_preimage (fun q hq => ?_)
      ((f.open_source.prod g.open_source).inter (hsep s)) (hsep t)
    exact (hfg q hq.1).continuousAt.continuousWithinAt
  have hpair : ∀ {x y}, x ∈ f.source → y ∈ g.source → ∀ A B : E₃ × E₃,
      pullback I₂ I₂ (Prod.map f g) (θ t) (x, y) ![A, B] = θ t (f x, g y)
        ![(mfderiv (𝓡 3) (𝓡 3) f x A.1, mfderiv (𝓡 3) (𝓡 3) g y A.2),
          (mfderiv (𝓡 3) (𝓡 3) f x B.1, mfderiv (𝓡 3) (𝓡 3) g y B.2)] := fun {x y} hx hy A B => by
    have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x :=
      (f.contMDiffOn_toFun.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hg : MDifferentiableAt (𝓡 3) (𝓡 3) g y :=
      (g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hfg' : HasMFDerivAt I₂ I₂ (Prod.map f g) (x, y)
        (((mfderiv (𝓡 3) (𝓡 3) f x).comp (ContinuousLinearMap.fst ℝ E₃ E₃)).prod
          ((mfderiv (𝓡 3) (𝓡 3) g y).comp (ContinuousLinearMap.snd ℝ E₃ E₃))) :=
      (hf.hasMFDerivAt.comp (x, y) (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) (x, y))).prodMk
        (hg.hasMFDerivAt.comp (x, y) (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) (x, y)))
    rw [pullback_apply, hfg'.mfderiv]
    exact congrArg (θ t (f x, g y)) (funext fun i => by fin_cases i <;> rfl)
  have hd : Dense ((P.gluing s).oldImage ×ˢ (P.gluing s).oldImage) :=
    (P.gluing s).dense_oldImage.prod (P.gluing s).dense_oldImage
  have key : pullback I₂ I₂ (Prod.map f g) (θ t) (x, y) = θ s (x, y) := by
    refine ((hθ t).pullback hVo (fun q hq => hfg q hq.1.1) fun q hq => hq.2).eqOn_of_dense
      ((hθ s).mono fun q hq => hq.1.2) hVo
      (K := ((P.gluing s).oldImage ×ˢ (P.gluing s).oldImage)ᶜ) (by rwa [compl_compl]) ?_
      ⟨⟨⟨hx, hy⟩, hxy⟩, hxy'⟩
    rintro ⟨x, y⟩ ⟨⟨⟨⟨hx, hy⟩, hxy⟩, hxy'⟩, hold⟩
    rw [mem_compl_iff, not_not] at hold
    obtain ⟨hxo, hyo⟩ := hold
    refine ext_pairs fun A₁ A₂ B₁ B₂ => ?_
    rw [hpair hx hy, hθe s _ hxy hxo hyo]
    obtain ⟨a, haO, ha, ha', rfl, hfa, hda⟩ := P.exists_old_of_mem_source h hx hxo
    obtain ⟨b, hbO, hb, hb', rfl, hgb, hdb⟩ := P.exists_old_of_mem_source h' hy hyo
    obtain ⟨A₁, rfl⟩ := ((P.gluing s).bijective_mfderiv_map ha).2 A₁
    obtain ⟨A₂, rfl⟩ := ((P.gluing s).bijective_mfderiv_map hb).2 A₂
    obtain ⟨B₁, rfl⟩ := ((P.gluing s).bijective_mfderiv_map ha).2 B₁
    obtain ⟨B₂, rfl⟩ := ((P.gluing s).bijective_mfderiv_map hb).2 B₂
    refine Eq.trans ?_ ((P.gluing s).pushPairs_pair ha hb _ _ _ _).symm
    have hfa' : f ((P.gluing s).map a) = (P.gluing t).map a := hfa
    have hgb' : g ((P.gluing s).map b) = (P.gluing t).map b := hgb
    have hda' : ∀ v : E₃, mfderiv (𝓡 3) (𝓡 3) f ((P.gluing s).map a)
        (mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map a v) =
          mfderiv (𝓡 3) (𝓡 3) (P.gluing t).map a v := hda
    have hdb' : ∀ v : E₃, mfderiv (𝓡 3) (𝓡 3) g ((P.gluing s).map b)
        (mfderiv (𝓡 3) (𝓡 3) (P.gluing s).map b v) =
          mfderiv (𝓡 3) (𝓡 3) (P.gluing t).map b v := hdb
    have hsep' : ((P.gluing t).map a, (P.gluing t).map b) ∈ (P.gluing t).separatedPairs p ρ := by
      rw [← hfa', ← hgb']
      exact hxy'
    refine (congrArg₂ (fun q (v : Fin 2 → E₃ × E₃) => θ t q v) (Prod.ext hfa' hgb')
      (funext fun i => ?_ : _ = ![((mfderiv (𝓡 3) (𝓡 3) (P.gluing t).map a A₁ : E₃),
        (mfderiv (𝓡 3) (𝓡 3) (P.gluing t).map b A₂ : E₃)),
        ((mfderiv (𝓡 3) (𝓡 3) (P.gluing t).map a B₁ : E₃),
          (mfderiv (𝓡 3) (𝓡 3) (P.gluing t).map b B₂ : E₃))])).trans
      ((DFunLike.congr_fun (hθe t _ hsep' (mem_image_of_mem _ ha') (mem_image_of_mem _ hb')) _).trans
        (((P.gluing t).pushPairs_pair ha' hb' _ _ _ _).trans ?_))
    · fin_cases i <;> exact Prod.ext (hda' _) (hdb' _)
    have hab : a ≠ b := fun e => hxy.1 (congrArg (P.gluing s).map e)
    rw [hα s t (a, b) hab fun i => ?_]
    by_cases hi : i ∈ s ↔ i ∈ t
    · exact Or.inl hi
    · exact Or.inr ⟨disjoint_left.1 ((P.same_or_disjoint h i).resolve_left hi) haO,
        disjoint_left.1 ((P.same_or_disjoint h' i).resolve_left hi) hbO⟩
  rw [← hpair hx hy A B, key]

/-- The carried direction maps are carried into each other. -/
theorem pushDirection_change {e : E₃ → M.carrier} {r : ℝ}
    (hendW : ∀ s, IsEndParametrisation (P.manifold s).orientation ((P.gluing s).map ∘ e))
    (heK : ∀ i w, e w ∉ P.support i)
    {H : Finset (Fin d) → M.carrier × M.carrier → E₃}
    (hH : ∀ s t (q : M.carrier × M.carrier),
      (∀ i, (i ∈ s ↔ i ∈ t) ∨ (q.1 ∉ P.support i ∧ q.2 ∉ P.support i)) → H s q = H t q)
    {s t : Finset (Fin d)} {o o' : Option (Fin d)} (h : SameState o s t) (h' : SameState o' s t)
    {x y : (P.manifold s).carrier} (hx : x ∈ (P.change s t o h).source)
    (hy : y ∈ (P.change s t o' h').source) :
    (P.gluing t).pushDirection e r (H t) (P.change s t o h x, P.change s t o' h' y) =
      (P.gluing s).pushDirection e r (H s) (x, y) := by
  by_cases hold : x ∈ (P.gluing s).oldImage ∧ y ∈ (P.gluing s).oldImage
  · obtain ⟨a, haO, ha, ha', rfl, hfa, -⟩ := P.exists_old_of_mem_source h hx hold.1
    obtain ⟨b, hbO, hb, hb', rfl, hgb, -⟩ := P.exists_old_of_mem_source h' hy hold.2
    rw [hfa, hgb, (P.gluing t).pushDirection_map e r _ ha' hb',
      (P.gluing s).pushDirection_map e r _ ha hb]
    refine (hH s t (a, b) fun i => ?_).symm
    by_cases hi : i ∈ s ↔ i ∈ t
    · exact Or.inl hi
    · exact Or.inr ⟨disjoint_left.1 ((P.same_or_disjoint h i).resolve_left hi) haO,
        disjoint_left.1 ((P.same_or_disjoint h' i).resolve_left hi) hbO⟩
  · rw [not_and_or] at hold
    rw [(P.gluing t).pushDirection_of_notMem e r _
        (hold.imp (P.change_notMem_oldImage h hx) (P.change_notMem_oldImage h' hy)),
      (P.gluing s).pushDirection_of_notMem e r _ hold, P.invertedEndField_change h hendW heK hx,
      P.invertedEndField_change h' hendW heK hy]

end Manifold3.KKT.GluedFamily

end
