import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CriticalTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps

/-!
# Movies moved to another interval of time

When a stretch of one cobordism is a stretch of another, run faster or slower at a constant rate,
a movie of the first is a movie of the second with the same drawings and steps, and so with the
same chain maps. This is how the movies of two cobordisms become one of their stack.

## Main definitions

* `LinkCobordism.AgreesRetimed`: an increasing affine change of time carries one stretch to another;
* `LinkHomology.Movie.retime`: the movie moved along it.
-/

noncomputable section

open Set CategoryTheory
open scoped ContDiff

namespace Canon

variable {L₀ L₁ M₀ M₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism M₀ M₁} {a b α β : ℝ}

namespace LinkCobordism

/-- The increasing change of time `t ↦ α t + β` carries the stretch of `T` from `a` to `b` to one
of `T'`, slices as oriented links included. -/
structure AgreesRetimed (T : LinkCobordism L₀ L₁) (T' : LinkCobordism M₀ M₁) (a b α β : ℝ) :
    Prop where
  /-- Time keeps its direction. -/
  pos : 0 < α
  /-- The points are the same. -/
  mem : ∀ x, ∀ t ∈ Icc a b, (x, α * t + β) ∈ T'.carrier ↔ (x, t) ∈ T.carrier
  /-- So are the oriented slices. -/
  isSliceAt : ∀ t ∈ Icc a b, ∀ L, T.IsSliceAt t L → T'.IsSliceAt (α * t + β) L

namespace AgreesRetimed

variable (h : AgreesRetimed T T' a b α β)

include h

theorem mono {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : AgreesRetimed T T' a' b' α β :=
  ⟨h.pos, fun x t ht => h.mem x t ⟨ha.trans ht.1, ht.2.trans hb⟩,
    fun t ht => h.isSliceAt t ⟨ha.trans ht.1, ht.2.trans hb⟩⟩

theorem mul_add_le {s t : ℝ} (hst : s ≤ t) : α * s + β ≤ α * t + β := by
  nlinarith [h.pos]

theorem mul_add_lt {s t : ℝ} (hst : s < t) : α * s + β < α * t + β := by
  nlinarith [h.pos]

theorem inv_retime (t : ℝ) : (α * t + β - β) / α = t := by
  field_simp [h.pos.ne']
  ring

theorem retime_inv (τ : ℝ) : α * ((τ - β) / α) + β = τ := by
  field_simp [h.pos.ne']
  ring

theorem inv_mem {τ : ℝ} (hτ : τ ∈ Icc (α * a + β) (α * b + β)) : (τ - β) / α ∈ Icc a b :=
  ⟨(le_div_iff₀ h.pos).2 (by linarith [hτ.1]), (div_le_iff₀ h.pos).2 (by linarith [hτ.2])⟩

theorem slice_eq {τ : ℝ} (hτ : τ ∈ Icc (α * a + β) (α * b + β)) :
    T'.slice τ = T.slice ((τ - β) / α) := by
  ext x
  rw [slice, slice, mem_ofPred_eq, mem_ofPred_eq, ← h.mem x _ (h.inv_mem hτ), h.retime_inv]

variable {L L' : Link}

/-- A sweep moved to the other stretch. -/
def sweep (γ : T.Sweep a b L L') : T'.Sweep (α * a + β) (α * b + β) L L' where
  le := h.mul_add_le γ.le
  link τ := γ.link ((τ - β) / α)
  component τ := γ.component ((τ - β) / α)
  final := γ.final
  start_eq i s := by
    have key : ∀ u, u = a → (γ.link u).curve (γ.component u i) s = L.curve i s := by
      rintro u rfl
      exact γ.start_eq i s
    exact key _ (h.inv_retime a)
  final_eq i := by
    obtain ⟨r, hr⟩ := γ.final_eq i
    have key : ∀ u, u = b → ∀ s,
        L'.curve (γ.final i) (r.toFun s) = (γ.link u).curve (γ.component u i) s := by
      rintro u rfl
      exact hr
    exact ⟨r, key _ (h.inv_retime b)⟩
  continuousOn i :=
    (γ.continuousOn i).comp (f := fun p : ℝ × ℝ => ((p.1 - β) / α, p.2))
      (Continuous.continuousOn (by fun_prop)) fun _ hp => ⟨h.inv_mem hp.1, trivial⟩
  continuousOn_deriv i :=
    (γ.continuousOn_deriv i).comp (f := fun p : ℝ × ℝ => ((p.1 - β) / α, p.2))
      (Continuous.continuousOn (by fun_prop)) fun _ hp => ⟨h.inv_mem hp.1, trivial⟩
  isSliceAt τ hτ := by
    simpa [h.retime_inv] using h.isSliceAt _ (h.inv_mem hτ) _ (γ.isSliceAt _ (h.inv_mem hτ))

theorem isLocalIsotopyPiece {U : Set (ℝ × ℝ)} (hp : T.IsLocalIsotopyPiece a b L L' U) :
    T'.IsLocalIsotopyPiece (α * a + β) (α * b + β) L L' U := by
  obtain ⟨hout, γ, hγ⟩ := hp
  exact ⟨hout, h.sweep γ, fun τ hτ => hγ _ (h.inv_mem hτ)⟩

variable {D D' : LinkDiagram} {V : D.Drawing L}

theorem isPlanarIsotopyPiece {V' : D'.Drawing L'} {M : D.Relabelling D'}
    (hp : T.IsPlanarIsotopyPiece a b V V' M) :
    T'.IsPlanarIsotopyPiece (α * a + β) (α * b + β) V V' M := by
  obtain ⟨γ, W, hW, hF⟩ := hp
  refine ⟨h.sweep γ, fun τ => W ((τ - β) / α), fun c => ⟨?_, ?_, ?_⟩, fun k => ⟨?_, (hF k).2⟩⟩
  · exact (hW c).1.comp (f := fun τ => (τ - β) / α) (Continuous.continuousOn (by fun_prop))
      fun _ hτ => h.inv_mem hτ
  · have key : ∀ u, u = a → (W u).crossingPoint c = V.crossingPoint c := by
      rintro u rfl
      exact (hW c).2.1
    exact key _ (h.inv_retime a)
  · have key : ∀ u, u = b → (W u).crossingPoint c = V'.crossingPoint (M.crossing c) := by
      rintro u rfl
      exact (hW c).2.2
    exact key _ (h.inv_retime b)
  · exact fun τ hτ => (hF k).1 _ (h.inv_mem hτ)

theorem isHandlePiece {centre : ℝ × ℝ} {radius : ℝ} {La Lb : Link} (hab : a ≤ b)
    (hsa : T.IsSliceAt a La) (hsb : T.IsSliceAt b Lb)
    (hp : T.IsHandlePiece a b L centre radius) :
    T'.IsHandlePiece (α * a + β) (α * b + β) L centre radius := by
  obtain ⟨hr, hout, ⟨g, hg, hgp⟩, ⟨e⟩, hone⟩ := hp
  refine ⟨hr, fun τ hτ => by rw [h.slice_eq hτ]; exact hout _ (h.inv_mem hτ),
    ⟨fun p => g (p.1, (p.2 - β) / α), hg.comp (by fun_prop), fun q hq => ?_⟩, ⟨?_⟩,
    hone.retime h.pos h.mem hsa hsb (h.isSliceAt a (left_mem_Icc.2 hab) _ hsa)
      (h.isSliceAt b (right_mem_Icc.2 hab) _ hsb)⟩
  · exact hgp (q.1, (q.2 - β) / α)
      ⟨(h.mem q.1 _ (h.inv_mem hq.2.2)).1 (by rw [h.retime_inv]; exact hq.1), hq.2.1,
        h.inv_mem hq.2.2⟩
  refine Homeomorph.trans ?_ e
  exact
    { toFun := fun q => ⟨(q.1.1, (q.1.2 - β) / α),
        (h.mem q.1.1 _ (h.inv_mem q.2.2.2)).1 (by rw [h.retime_inv]; exact q.2.1), q.2.2.1,
        h.inv_mem q.2.2.2⟩
      invFun := fun q => ⟨(q.1.1, α * q.1.2 + β), (h.mem q.1.1 _ q.2.2.2).2 q.2.1, q.2.2.1,
        h.mul_add_le q.2.2.2.1, h.mul_add_le q.2.2.2.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (h.retime_inv q.1.2))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (h.inv_retime q.1.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

theorem isCirclePiece {V' : D.addCircle.Drawing L'} (hab : a ≤ b)
    (hp : T.IsCirclePiece a b V V') : T'.IsCirclePiece (α * a + β) (α * b + β) V V' := by
  obtain ⟨hs, centre, radius, hh, hrest⟩ := hp
  have ha := h.isSliceAt a (left_mem_Icc.2 hab)
  have hb := h.isSliceAt b (right_mem_Icc.2 hab)
  refine ⟨hs.imp (fun p => ⟨ha _ p.1, hb _ p.2⟩) fun p => ⟨ha _ p.1, hb _ p.2⟩, centre, radius,
    ?_, hrest⟩
  rcases hs with hs | hs
  exacts [h.isHandlePiece hab hs.1 hs.2 hh, h.isHandlePiece hab hs.1 hs.2 hh]

theorem isSaddlePiece {band : D.SaddleBand} {V' : (D.saddle band).Drawing L'} (hab : a ≤ b)
    (hp : T.IsSaddlePiece a b band V V') :
    T'.IsSaddlePiece (α * a + β) (α * b + β) band V V' := by
  obtain ⟨⟨hsa, hsb⟩, centre, radius, hh, hno, hag, hold, hnew, hext⟩ := hp
  have ha := h.isSliceAt a (left_mem_Icc.2 hab) _ hsa
  have hb := h.isSliceAt b (right_mem_Icc.2 hab) _ hsb
  refine ⟨⟨ha, hb⟩, centre, radius, h.isHandlePiece hab hsa hsb hh, hno, hag, hold, hnew,
    fun p hp hd ht => ?_⟩
  have ht' : (p.2 - β) / α ∈ Ioo a b := by
    refine ⟨(h.inv_mem ht).1.lt_of_ne fun e => ?_, (h.inv_mem ht).2.lt_of_ne fun e => ?_⟩
    · exact IsSliceAt.not_isCriticalPoint (by rw [← h.retime_inv p.2, ← e]; exact ha) hp
    · exact IsSliceAt.not_isCriticalPoint (by rw [← h.retime_inv p.2, e]; exact hb) hp
  rw [show p = (p.1, α * ((p.2 - β) / α) + β) from Prod.ext rfl (h.retime_inv p.2).symm] at hp ⊢
  exact not_isLocalExtrOn_retime h.pos h.mem ht' (hext (p.1, (p.2 - β) / α)
    ((isCriticalPoint_retime_iff h.pos h.mem ht').1 hp) hd (h.inv_mem ht))

end AgreesRetimed

end LinkCobordism

namespace LinkHomology

open LinkCobordism

variable {D D' : LinkDiagram} {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'}

/-- A step swept out over one stretch is swept out over the other. -/
theorem MovieStep.IsSweptOut.retime {step : MovieStep D D'} (hs : step.IsSweptOut T a b V V')
    (hab : a ≤ b) (h : AgreesRetimed T T' a b α β) :
    step.IsSweptOut T' (α * a + β) (α * b + β) V V' := by
  cases step with
  | relabel M => exact h.isPlanarIsotopyPiece hs
  | move m =>
    obtain ⟨c, r, hp, hd⟩ := hs
    exact ⟨c, r, h.isLocalIsotopyPiece hp, hd⟩
  | unmove m =>
    obtain ⟨c, r, hp, hd⟩ := hs
    exact ⟨c, r, h.isLocalIsotopyPiece hp, hd⟩
  | birth =>
    exact ⟨⟨h.isSliceAt a (left_mem_Icc.2 hab) _ hs.1.1,
      h.isSliceAt b (right_mem_Icc.2 hab) _ hs.1.2⟩, h.isCirclePiece hab hs.2⟩
  | death =>
    exact ⟨⟨h.isSliceAt a (left_mem_Icc.2 hab) _ hs.1.1,
      h.isSliceAt b (right_mem_Icc.2 hab) _ hs.1.2⟩, h.isCirclePiece hab hs.2⟩
  | saddle _ band => exact h.isSaddlePiece hab hs

namespace Movie

/-- The movie moved to the other stretch, with the same drawings and steps. -/
def retime (T' : LinkCobordism M₀ M₁) (α β : ℝ) : ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ}
    {V' : D'.Drawing L'}, Movie T a V b V' → AgreesRetimed T T' a b α β →
      Movie T' (α * a + β) V (α * b + β) V'
  | _, _, _, _, .nil _, _ => .nil V
  | _, _, _, _, .cons init step lt hs hw, h =>
    .cons (retime T' α β init (h.mono le_rfl lt.le)) step (h.mul_add_lt lt)
      (h.isSliceAt _ ⟨init.le.trans lt.le, le_rfl⟩ _ hs)
      (hw.retime lt.le (h.mono init.le le_rfl))

/-- Moving a movie in time leaves its formal chain maps as they are. -/
theorem isFormalMovieMap_retime_iff {k : Type*} [CommRing k] : ∀ {D' : LinkDiagram} {L' : Link}
    {b : ℝ} {V' : D'.Drawing L'} (m : Movie T a V b V') (h : AgreesRetimed T T' a b α β)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket k hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket k hD'),
    (m.retime T' α β h).IsFormalMovieMap k hD hD' φ ↔ m.IsFormalMovieMap k hD hD' φ
  | _, _, _, _, .nil _, _, _, _, _ => by simp only [retime, IsFormalMovieMap]
  | _, _, _, _, .cons init step lt hs hw, h, hD, hD', φ => by
    simp only [retime, IsFormalMovieMap]
    exact exists_congr fun hE => exists_congr fun ψ => exists_congr fun χ =>
      and_congr (isFormalMovieMap_retime_iff init (h.mono le_rfl lt.le) hD hE ψ) Iff.rfl

/-- The formal chain maps of two movies compose. -/
theorem isFormalMovieMap_append_iff {k : Type*} [CommRing k] {b : ℝ}
    (m : Movie T a V b V') : ∀ {D'' : LinkDiagram} {L'' : Link} {c : ℝ} {W : D''.Drawing L''}
    (m' : Movie T b V' c W) (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar)
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket k hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D'').bracket k hD''),
    (m.append m').IsFormalMovieMap k hD hD'' φ ↔
      ∃ (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) (ψ : _) (χ : _),
        m.IsFormalMovieMap k hD hD' ψ ∧ m'.IsFormalMovieMap k hD' hD'' χ ∧ φ = ψ ≫ χ
  | _, _, _, _, .nil _, hD, hD'', φ => by
    simp only [append, IsFormalMovieMap]
    exact ⟨fun h => ⟨hD'', φ, _, h, rfl, (Category.comp_id φ).symm⟩,
      fun ⟨_, ψ, _, hψ, e, h⟩ => by rw [h, e, Category.comp_id]; exact hψ⟩
  | _, _, _, _, .cons init step lt hs hw, hD, hD'', φ => by
    simp only [append, IsFormalMovieMap]
    constructor
    · rintro ⟨hE, ψ₁, χ, hψ₁, hχ, rfl⟩
      obtain ⟨hD', ψ, ψ', hψ, hψ', rfl⟩ :=
        (isFormalMovieMap_append_iff m init hD hE ψ₁).1 hψ₁
      exact ⟨hD', ψ, ψ' ≫ χ, hψ, ⟨hE, ψ', χ, hψ', hχ, rfl⟩, Category.assoc ψ ψ' χ⟩
    · rintro ⟨hD', ψ, _, hψ, ⟨hE, ψ', χ, hψ', hχ, rfl⟩, rfl⟩
      exact ⟨hE, ψ ≫ ψ', χ,
        (isFormalMovieMap_append_iff m init hD hE _).2 ⟨hD', ψ, ψ', hψ, hψ', rfl⟩,
        hχ, (Category.assoc ψ ψ' χ).symm⟩

end Movie

end LinkHomology

end Canon
