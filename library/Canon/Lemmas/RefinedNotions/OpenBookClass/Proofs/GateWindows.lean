/-
Lemmas only: vertices with one lower system whose upper ones avoid a gate have joined windows.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.CarriedTuples
import Canon.Lemmas.RefinedNotions.OpenBookClass.GateCount
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.FingerGuards
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LongGate
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedPages
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.RibbonCore
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.Segment

/-!
# Windows behind a gate

The lower circles of a diagram enter a set through a gate only.  If there is room for fingers of all
of them but one with a dual disc, moves over the integers then join the generators with all points
but one in the set at two vertices with these lower circles whose upper circles avoid the gate: they
are joined off the gate, since it shrinks to the basepoint.

## Main results

* `RefinedNotions.IsGate.keepsWindows`: the parts of the circles behind the gate are kept.
* `RefinedNotions.IsGate.joinsWindows`: two vertices with the same lower circles.
* `RefinedNotions.joinsWindows_of_isFrameAngle`: two vertices on the lower circles of a frame.
-/

open Set Function Canon FloerAnalysis FloerAnalysis.MOV HeegaardFloer Manifold3
open FurtherProofs.ContactClass FurtherProofs.FloerNaturality FloerTheory
open FurtherTheory.FloerNaturality.OneSurface
open FloerAnalysis.Surgery (WindingFrame coreLevel coreLevel_mem exp_coreLevel)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

/-- **The parts of the circles behind a gate** are kept off it. -/
theorem IsGate.keepsWindows {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} {a : Fin d → Circle → S} {i₀ : Fin d} {T : Set S} {ψ : ℂ → S} {O : Set ℂ} {p q : ℝ}
    (h : IsGate a i₀ T ψ O p q) (ha : CurveFamily.IsCurveFamily a) :
    KeepsWindows a (ψ q) (ψ '' segment ℝ (p : ℂ) q) {ψ p, ψ q} (fun k => range (a k) ∩ T)
      (.const Unit (OrderDual.toDual {i₀}ᶜ)) where
  basepoint_mem := mem_image_of_mem ψ (right_mem_segment ℝ _ _)
  finite := toFinite _
  subset := pair_subset (mem_image_of_mem ψ (left_mem_segment ℝ _ _))
    (mem_image_of_mem ψ (right_mem_segment ℝ _ _))
  disjoint := disjoint_left.2 fun x hx => by
    rcases hx with rfl | rfl
    exacts [h.left_notMem, h.right_notMem]
  keepsTuples _ := h.keepsTuples ha
  map_mem_iff Φ hΦ x hx j := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact and_congr ((iff_of_eq (congrArg (Φ.map 1 x ∈ ·) (hΦ 1 j).symm)).trans
      (Φ.map 1).injective.mem_set_image) (h.map_mem_iff ha Φ (fun t => hΦ t k) hk 1)

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X Flavour.hat s}
  {i₀ : Fin (n.diagram.genus + 1 - 1)} {O : Set ℂ} {p q : ℝ}

/-- Vertices with the same lower circles, on the surface of the first one. -/
private theorem joinsWindows_of_surface
    {a : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface} {T K : Set n.diagram.Surface}
    {ψ : ℂ → n.diagram.Surface} (h : IsGate a i₀ T ψ O p q) (hK : K = ψ '' segment ℝ (p : ℂ) q)
    (ha : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    {Ω : Set n.diagram.Surface} (hΩ : IsFingerRoom a i₀ K (ψ q) Ω)
    (hd : HasDualDisc n.diagram.inclusion (a i₀)) (hw : ψ q = n.diagram.basepoint)
    (hm : ∀ m ∈ ({n, n'} : Set (FloerVertex X Flavour.hat s)),
      m.diagram.lowerBody = n.diagram.lowerBody ∧
      (range fun i => range (m.diagram.inclusion ∘ m.diagram.lower i)) =
        (range fun i => range (n.diagram.inclusion ∘ a i)) ∧
      ∀ i, Disjoint (n.diagram.inclusion '' K) (range (m.diagram.inclusion ∘ m.diagram.upper i))) :
    JoinsWindows
      (windows (fun k => n.diagram.inclusion '' (range (a k) ∩ T)) n ∘
        OrderHom.const Unit (OrderDual.toDual {i₀}ᶜ))
      (windows (fun k => n.diagram.inclusion '' (range (a k) ∩ T)) n' ∘
        OrderHom.const Unit (OrderDual.toDual {i₀}ᶜ)) := by
  have hg : 0 < n.diagram.genus := by
    have := i₀.pos
    omega
  have hover := n.isOver_stage hg
  have hside := hover.isSide
  have hinj := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hwX : (n.stage hg).map '' range (n.stage hg).diagram.w = {X.basepoint} := by
    rw [hover.basepoint_eq, n.inclusion_basepoint]
  have hwr : range (n.stage hg).diagram.w = {ψ q} :=
    (range_const (ι := Fin 1)).trans (congrArg _ hw.symm)
  -- each vertex has an upper system on the surface beside the given circles
  have pair : ∀ m ∈ ({n, n'} : Set (FloerVertex X Flavour.hat s)),
      ∃ (b : Fin (n.stage hg).diagram.d → Circle → n.diagram.Surface)
        (g : (n.stage hg).IsSystemPair a b),
        g.stage.IsOver m.diagram ∧ Disjoint K (circleSet b) := by
    intro m hmm
    obtain ⟨hb, hl, hu⟩ := hm m hmm
    have hup := (upperBody_eq_of_lowerBody_eq hb).trans hover.upperBody_eq
    obtain ⟨c, φ, hφ, g⟩ : ∃ (c : (n.stage hg).diagram.d = m.diagram.genus + 1 - 1)
        (φ : m.diagram.Surface → n.diagram.Surface), n.diagram.inclusion ∘ φ = m.diagram.inclusion ∧
        (n.stage hg).IsSystemPair (fun i => φ ∘ m.diagram.lower (Fin.cast c i))
          fun i => φ ∘ m.diagram.upper (Fin.cast c i) :=
      let ⟨c, φ, h⟩ := exists_isSystemPair (n.stage hg) hwX m (genus_eq_of_lowerBody_eq hb ▸ hg) hup
      ⟨c, φ, h⟩
    have hr : ∀ u : Fin (m.diagram.genus + 1 - 1) → Circle → m.diagram.Surface,
        (range fun i => range (m.diagram.inclusion ∘ u i)) =
          range fun i => range (n.diagram.inclusion ∘ φ ∘ u (Fin.cast c i)) := fun u => by
      simp only [← comp_assoc, hφ]
      exact ((finCongr c).surjective.range_comp fun i => range (m.diagram.inclusion ∘ u i)).symm
    have hlow : (range fun i => range (a i)) =
        range fun i => range (φ ∘ m.diagram.lower (Fin.cast c i)) := by
      refine hinj.image_injective.image_injective ?_
      rw [← range_comp, ← range_comp]
      refine Eq.trans ?_ ((hl.symm.trans (hr _)).trans ?_) <;>
        exact congrArg range (funext fun i => by rw [comp_apply, range_comp])
    have hex : ∀ i, ∃ k, range (φ ∘ m.diagram.lower (Fin.cast c k)) = range (a i) := fun i =>
      hlow.le ⟨i, rfl⟩
    have hx : CurveFamily.Crosses (fun i => φ ∘ m.diagram.upper (Fin.cast c i)) a :=
      fun j i _ _ h => by
        obtain ⟨k, hk⟩ := hex i
        exact HS.transverse_of_range_eq (g.upper.isSmoothEmbedding j) (g.lower.isSmoothEmbedding k)
          (ha i) hk.symm (crosses_symm g.crosses j k) h
    refine ⟨_, ⟨rfl, ⟨ha, had, fun i => ?_, ?_⟩, g.upper, crosses_symm hx, fun i => ?_,
      g.upper_bounds⟩, ⟨hb.trans hover.lowerBody_eq, hup, hl, hr _,
        hwX.trans (congrArg _ m.inclusion_basepoint.symm)⟩, ?_⟩
    · obtain ⟨k, hk⟩ := hex i
      exact hk ▸ g.lower.disjoint_avoid k
    · have hc : ⋃ i, range (a i) = ⋃ i, range (φ ∘ m.diagram.lower (Fin.cast c i)) :=
        (sUnion_range _).symm.trans ((congrArg sUnion hlow).trans (sUnion_range _))
      exact hc ▸ g.lower.isPreconnected_compl
    · obtain ⟨k, hk⟩ := hex i
      exact (congrArg (fun s : Set n.diagram.Surface => Bridge.BoundsSingularDisc
        (closure (n.stage hg).side) (n.diagram.inclusion '' s)) hk).mp (g.lower_bounds k)
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (hu (Fin.cast c i)) (mem_image_of_mem _ hx) ⟨u, (congrFun hφ _).symm⟩
  obtain ⟨b, g, o, hb⟩ := pair n (.inl rfl)
  obtain ⟨b', g', o', hb'⟩ := pair n' (.inr rfl)
  -- the gate shrinks to the basepoint
  have hpq : segment ℝ (p : ℂ) q = (fun t : ℝ => (t : ℂ)) '' Icc p q :=
    (image_id _).symm.trans (image_segment_ofReal id h.le)
  have hseg : segment ℝ (p : ℂ) q ⊆ O := hpq.trans_subset (image_subset_iff.2 h.mem)
  have hKc : IsClosed K := hK ▸
    (IsCompact.image_of_continuousOn (hpq ▸ isCompact_Icc.image Complex.continuous_ofReal)
      (h.isDisc.contMDiffOn.continuousOn.mono hseg)).isClosed
  have hqK : {ψ q} ⊆ ψ '' segment ℝ (q : ℂ) p :=
    singleton_subset_iff.2 (mem_image_of_mem ψ (left_mem_segment ℝ _ _))
  have hs : ShrinksTo K {ψ q} := by
    have := shrinksTo_union_segment (isClosed_singleton (x := ψ q)) h.isDisc
      ((segment_symm ℝ (q : ℂ) p).trans_subset hseg) (inter_eq_left.2 hqK)
    rwa [union_eq_right.2 hqK, segment_symm, ← hK] at this
  have : ConnectedSpace X.toClosed.carrier := X.connectedSpace
  have : CompactSpace n.diagram.Surface := (n.stage hg).diagram.isOfType.compactSpace
  have hW := h.keepsWindows (isCurveFamily_of_isSystem g.lower)
  rw [hw, ← hK] at hW
  exact (followsMoves_upper g.lower g.lower_bounds hW).of_systemsJoined
    (hasGuards_of_isFingerRoom hside X.orientation s g.lower g.lower_bounds hwr
      (hK ▸ mem_image_of_mem ψ (right_mem_segment ℝ _ _)) hΩ hd)
    (hwr.trans_subset (hK ▸ segment_symm ℝ (q : ℂ) p ▸ hqK)) hKc
    ((congrArg (ShrinksTo K) hwr).mpr hs) ha had
    ⟨⟨g.upper, g.upper_bounds⟩, g.crosses, hb, exists_isGuard g (o.stage_isAdmissibleFor hside)⟩
    ⟨⟨g'.upper, g'.upper_bounds⟩, g'.crosses, hb',
      exists_isGuard g' (o'.stage_isAdmissibleFor hside)⟩
    (systemsJoined_of_boundsIn hside g.upper g'.upper (.inr ⟨g.upper_bounds, g'.upper_bounds⟩))
    g g' n n' o o'

section Surface

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X Flavour.hat s} {g : ℕ}
  {H : Set X.carrier} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ι : S → X.carrier} {α β β' : Fin (g + 1 - 1) → Circle → S} {i₀ : Fin (g + 1 - 1)}

/-- **Two vertices with the same lower circles** have joined windows behind a gate which their upper
circles avoid, if there is room for fingers of the lower circles but one with a dual disc. -/
theorem IsGate.joinsWindows {T : Set S} {ψ : ℂ → S} {O : Set ℂ} {p q : ℝ}
    (h : IsGate α i₀ T ψ O p q) (hα : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (had : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    {Ω : Set S} (hΩ : IsFingerRoom α i₀ (ψ '' segment ℝ (p : ℂ) q) (ψ q) Ω)
    (hd : HasDualDisc ι (α i₀)) (hw : ι (ψ q) = X.basepoint)
    (hD : IsComplexHeegaardDiagram X.orientation g 1 n.diagram.lowerBody H (fun i => ι ∘ α i)
      (fun i => ι ∘ β i) (fun _ => ι (ψ q)) ι)
    (ha : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (ι ∘ α i))
    (hb : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (ι ∘ β i))
    (hβ : Disjoint (ψ '' segment ℝ (p : ℂ) q) (circleSet β))
    (hn : n'.diagram.lowerBody = n.diagram.lowerBody)
    (ha' : (range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i)) =
      range fun i => range (ι ∘ α i))
    (hb' : (range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i)) =
      range fun i => range (ι ∘ β' i))
    (hβ' : Disjoint (ψ '' segment ℝ (p : ℂ) q) (circleSet β')) :
    JoinsWindows (fun _ : Unit => {x : n.diagram.spinGenerators s | ∀ k ≠ i₀,
        ∃ y ∈ SymmetricProductSpace.points x.1.1, ∃ z ∈ range (α k),
          n.diagram.inclusion y = ι z ∧ z ∈ T})
      fun _ : Unit => {x : n'.diagram.spinGenerators s | ∀ k ≠ i₀,
        ∃ y ∈ SymmetricProductSpace.points x.1.1, ∃ z ∈ range (α k),
          n'.diagram.inclusion y = ι z ∧ z ∈ T} := by
  have hg : 0 < n.diagram.genus + 1 - 1 := by
    obtain ⟨i, -⟩ := ha.ge (mem_range_self i₀)
    exact i.pos
  obtain ⟨e, he, heι⟩ := exists_diffeomorph_of_lowerBody hg i₀.pos hD
  replace heι : n.diagram.inclusion ∘ e = ι := funext heι
  have hinj := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hι := hD.complexStructure.isEmbedding.injective
  have hl := (DiagramClasses.isCurveFamily_and_crosses (a := n.diagram.lower) (b := n.diagram.upper)
    n.diagram.isDiagram fun _ _ => ⟨rfl, rfl⟩).1
  obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective hinj (hl.disjoint hij))
    (Transport.injective_range_of_disjoint fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective hι (had hij)) ha
  obtain rfl : g = n.diagram.genus := by simpa using Fintype.card_congr τ
  have hαe : (range fun i => range (n.diagram.inclusion ∘ e ∘ α i)) =
      range fun i => range (ι ∘ α i) := by
    simp only [← comp_assoc, heι]
  have hdis : ∀ {m : FloerVertex X Flavour.hat s} {b : Fin (n.diagram.genus + 1 - 1) → Circle → S},
      (range fun i => range (m.diagram.inclusion ∘ m.diagram.upper i)) =
        (range fun i => range (ι ∘ b i)) → Disjoint (ψ '' segment ℝ (p : ℂ) q) (circleSet b) →
      ∀ i, Disjoint (n.diagram.inclusion '' ((e ∘ ψ) '' segment ℝ (p : ℂ) q))
        (range (m.diagram.inclusion ∘ m.diagram.upper i)) := fun {m b} h h' i => by
    obtain ⟨j, hj : range (ι ∘ b j) = range (m.diagram.inclusion ∘ m.diagram.upper i)⟩ :=
      h.le ⟨i, rfl⟩
    rw [← hj, range_comp, image_comp, ← image_comp n.diagram.inclusion, heι]
    exact disjoint_image_of_injective hι (h'.mono_right (subset_iUnion (fun i => range (b i)) j))
  have hset : ∀ m : FloerVertex X Flavour.hat s, (fun _ : Unit => {x : m.diagram.spinGenerators s |
      ∀ k ≠ i₀, ∃ y ∈ SymmetricProductSpace.points x.1.1, ∃ z ∈ range (α k),
        m.diagram.inclusion y = ι z ∧ z ∈ T}) =
      windows (fun k => n.diagram.inclusion '' (range (e ∘ α k) ∩ e '' T)) m ∘
        OrderHom.const Unit (OrderDual.toDual {i₀}ᶜ) := fun m => by
    have hW : ∀ k, n.diagram.inclusion '' (range (e ∘ α k) ∩ e '' T) = ι '' (range (α k) ∩ T) :=
      fun k => by
        rw [range_comp, ← image_inter (f := ⇑e) e.injective, ← image_comp, heι]
    have hx : ∀ (k : Fin (n.diagram.genus + 1 - 1)) (y : X.carrier),
        (∃ z ∈ range (α k), y = ι z ∧ z ∈ T) ↔
          y ∈ n.diagram.inclusion '' (range (e ∘ α k) ∩ e '' T) := fun k y => by
      rw [hW]
      exact exists_congr fun z => ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1.symm⟩,
        fun h => ⟨h.1.1, h.2.symm, h.1.2⟩⟩
    simp only [hx]
    exact funext fun _ => Set.ext fun x => ⟨fun h j => h j.1 j.2, fun h k hk => h ⟨k, hk⟩⟩
  rw [hset n, hset n']
  refine joinsWindows_of_surface (h.map (fun i => (hα i).contMDiff) e he) rfl
    (fun i => (hα i).diffeomorph_comp e) (fun i j hij => ?_)
    (image_comp e ψ _ ▸ hΩ.map e.toHomeomorph) (hd.map e.toHomeomorph heι)
    (hinj ((congrFun heι _).trans (hw.trans n.inclusion_basepoint.symm))) ?_
  · change Disjoint (range (e ∘ α i)) (range (e ∘ α j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective e.injective (had hij)
  · rintro m (rfl | rfl)
    · exact ⟨rfl, ha.trans hαe.symm, hdis hb hβ⟩
    · exact ⟨hn, ha'.trans hαe.symm, hdis hb' hβ'⟩

/-- **Two vertices on the lower circles of a frame with an angle** have joined windows between the
longitude and the lower circle `i₀`, if their upper circles miss the longitude off the band of the
meridian, the frame has a least generator, its other cores meet `i₀` and the meridian bounds a
disc. -/
theorem joinsWindows_of_isFrameAngle {F : WindingFrame S g} {i₀ : Fin g} {A : C(S, Circle)}
    {β β' : Fin g → Circle → S} (hA : IsFrameAngle F i₀ A)
    (hlong : ∀ x, A x = Circle.exp F.s₀ ↔ x ∈ range F.long) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    {c : Fin g → Circle} (hc : IsLeastTuple F A c)
    (hcore : ∀ j, j ≠ F.μ → ∃ u, F.core j u ∈ range (F.lower i₀))
    {E : C(Metric.closedBall (0 : ℂ) 1, X.carrier)}
    (hE : ∀ (x : Metric.closedBall (0 : ℂ) 1) (s : Circle), (x : ℂ) = s → E x = ι (F.core F.μ s))
    (hw : ι (F.band F.μ (F.s₀, t)) = X.basepoint)
    (hD : IsComplexHeegaardDiagram X.orientation g 1 n.diagram.lowerBody H (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ β i) (fun _ => ι (F.band F.μ (F.s₀, t))) ι)
    (ha : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (ι ∘ F.lower i))
    (hb : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (ι ∘ β i))
    (hβ : Disjoint ((fun θ : ℝ => F.long (Circle.exp θ)) '' Icc t (2 * π - t)) (circleSet β))
    (hn : n'.diagram.lowerBody = n.diagram.lowerBody)
    (ha' : (range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i)) =
      range fun i => range (ι ∘ F.lower i))
    (hb' : (range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i)) =
      range fun i => range (ι ∘ β' i))
    (hβ' : Disjoint ((fun θ : ℝ => F.long (Circle.exp θ)) '' Icc t (2 * π - t)) (circleSet β')) :
    JoinsWindows (fun _ : Unit => {x : n.diagram.spinGenerators s | ∀ i ≠ i₀,
        ∃ p ∈ SymmetricProductSpace.points x.1.1, ∃ q ∈ range (F.lower i),
          n.diagram.inclusion p = ι q ∧ coreLevel F.s₀ (A q) < 0})
      fun _ : Unit => {x : n'.diagram.spinGenerators s | ∀ i ≠ i₀,
        ∃ p ∈ SymmetricProductSpace.points x.1.1, ∃ q ∈ range (F.lower i),
          n'.diagram.inclusion p = ι q ∧ coreLevel F.s₀ (A q) < 0} := by
  obtain ⟨ψ, O, p, q, h, -, hq, hK⟩ := exists_isGate_long hA hlong ht ht1
  have hι := hD.complexStructure.isEmbedding.injective
  have hset : ∀ (m : FloerVertex X Flavour.hat s) {b : Fin g → Circle → S},
      (range fun i => range (m.diagram.inclusion ∘ m.diagram.upper i)) =
        (range fun i => range (ι ∘ b i)) →
      Disjoint ((fun θ : ℝ => F.long (Circle.exp θ)) '' Icc t (2 * π - t)) (circleSet b) →
      {x : m.diagram.spinGenerators s | ∀ i ≠ i₀,
        ∃ p ∈ SymmetricProductSpace.points x.1.1, ∃ q ∈ range (F.lower i),
          m.diagram.inclusion p = ι q ∧ coreLevel F.s₀ (A q) < 0} =
      {x : m.diagram.spinGenerators s | ∀ i ≠ i₀,
        ∃ p ∈ SymmetricProductSpace.points x.1.1, ∃ q ∈ range (F.lower i),
          m.diagram.inclusion p = ι q ∧ coreLevel F.s₀ (A q) ∈ Ioo (F.s₀ - 2 * π) 0} := by
    intro m b hm hd
    refine Set.ext fun x => forall₂_congr fun i hi => exists_congr fun y =>
      and_congr_right fun hy => exists_congr fun z => and_congr_right fun hz =>
      and_congr_right fun hyz => ⟨fun h0 => ⟨lt_of_le_of_ne (coreLevel_mem _ _).1 fun e => ?_, h0⟩,
        fun h0 => h0.2⟩
    have he := exp_coreLevel F.s₀ (A z)
    -- a point of a generator on the longitude is on an upper circle off the band of the meridian
    rw [← e, Circle.exp_sub, Circle.exp_two_pi, div_one] at he
    obtain ⟨u, rfl⟩ := (hlong z).1 he.symm
    obtain ⟨θ, hθ, rfl⟩ := exists_mem_Icc_of_long_mem ht ht1 (mem_iUnion.2 ⟨i, hz⟩)
    obtain ⟨v, hv, hvx⟩ := x.1.2.2
    rw [← hvx, SymmetricProductSpace.mem_points_mk] at hy
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨w, hw⟩ := hv k
    obtain ⟨j, hj⟩ := hm.le ⟨k, rfl⟩
    obtain ⟨w', hw'⟩ := hj.ge ⟨w, (congrArg m.diagram.inclusion hw).trans hyz⟩
    exact disjoint_left.1 hd (mem_image_of_mem _ hθ) (mem_iUnion.2 ⟨j, w', hι hw'⟩)
  simp only [hset n hb hβ, hset n' hb' hβ']
  have : CompactSpace S := F.isOfType.compactSpace
  obtain ⟨Ω, hΩ⟩ := exists_isFingerRoom_long hA hc hcore (t := t) (abs_lt.2 ⟨by linarith, ht1⟩)
  replace hΩ := hΩ.mono (hK.trans_subset (image_subset_iff.2 fun θ _ => mem_range_self _))
  rw [← hK] at hβ hβ'
  rw [← hq] at hw hD hΩ
  exact h.joinsWindows F.lower_isSmoothEmbedding F.lower_disjoint hΩ
    ⟨A, ⟨_, (F.isSmoothEmbedding_core F.μ).contMDiff.continuous⟩, E, hA.eq_one_iff, hA.core_self,
      hE⟩ hw hD ha hb hβ hn ha' hb' hβ'

end Surface

end RefinedNotions

end
