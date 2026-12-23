import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Theory
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie

/-!
# Values kept by small shifts

A stretch of a surface has a stable value when, for some finitely many times of general position,
every fine surface got by a small enough shift that fixes the space at these times has that
value over the stretch. Given morphisms for the steps of movies, a movie has the composites of
those of its steps; where the steps have their morphisms as stable values, so has the movie.

## Main definitions

* `LinkCobordism.ColumnTheory.IsStableValue`;
* `LinkCobordism.ColumnTheory.IsMovieValue`.

## Main results

* `LinkCobordism.IsShifted.isSliceAt`;
* `LinkCobordism.ColumnTheory.IsStableValue.trans`;
* `LinkCobordism.ColumnTheory.IsMovieValue.isStableValue`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory LinkHomology

/-- A shift that fixes the space at a time keeps the slice there. -/
theorem IsShifted.isSliceAt {L₀ L₁ L : Link} {T G : LinkCobordism L₀ L₁}
    {w : SpaceTime → SpaceTime} {ε t : ℝ} (hG : T.IsShifted w G) (hw : IsSmallShift ε w)
    (hε : ε ≤ 1 / 2)
    (hfix : ∀ z, w (z, t) = 0) (h : T.IsSliceAt t L) : G.IsSliceAt t L := by
  have hmem : ∀ z, ((z, t) : SpaceTime) ∈ G.carrier ↔ ((z, t) : SpaceTime) ∈ T.carrier := by
    intro z
    rw [hG.carrier_eq]
    refine ⟨fun ⟨q, hq, e⟩ => ?_, fun hz => ⟨(z, t), hz, by simp [hfix]⟩⟩
    obtain rfl : q = (z, t) := hw.injective hε (e.trans (by simp [hfix]))
    exact hq
  refine ⟨Eq.trans (Set.ext fun z => hmem z) h.1, fun i s => ?_⟩
  obtain ⟨v, hv, hpos⟩ := h.2 i s
  set p : SpaceTime := (L.curve i s, t) with hp
  have hhor : ∀ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ w p (u, 0) = 0 := fun u => by
    have hd : HasDerivAt (fun r : ℝ => w (p + r • ((u, 0) : SpaceTime)))
        (fderiv ℝ w p (u, 0)) 0 := by
      refine (hw.contDiff.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 ?_
        (by simp)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((u, 0) : SpaceTime)).const_add p
    have h0 : (fun r : ℝ => w (p + r • ((u, 0) : SpaceTime))) = fun _ => 0 := funext fun r => by
      simp [hp, hfix]
    rw [h0] at hd
    exact (hasDerivAt_const (0 : ℝ) (0 : SpaceTime)).unique hd |>.symm
  refine ⟨v + fderiv ℝ w p v, ?_, ?_⟩
  · have hsplit : fderiv ℝ w p v = v.2 • fderiv ℝ w p (0, 1) := by
      have : v = (v.1, (0 : ℝ)) + v.2 • ((0, 1) : SpaceTime) := by ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, hhor, zero_add]
    have hle : |(fderiv ℝ w p (0, 1)).2| ≤ ε := by
      refine (norm_snd_le _).trans (((fderiv ℝ w p).le_of_opNorm_le (hw.norm_fderiv_le p) _).trans
        ?_)
      simp
    rw [Prod.snd_add, hsplit, Prod.smul_snd, smul_eq_mul]
    nlinarith [abs_le.1 hle]
  · simpa [hp, hfix, show fderiv ℝ w (L.curve i s, t) (deriv (L.curve i) s, 0) = 0 from hhor _]
      using hG.isPositiveFrame p v _ hpos

namespace ColumnTheory

variable {C : Type*} [Category C] (Θ : ColumnTheory C) {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- For some finitely many times of general position, every fine surface got by a small enough
shift that fixes the space at these times has the value `φ` over the stretch. -/
def IsStableValue (a : ℝ) (X : DrawnDiagram) (b : ℝ) (Y : DrawnDiagram)
    (φ : Θ.obj X ⟶ Θ.obj Y) : Prop :=
  ∃ (F : Finset ℝ) (ε : ℝ), 0 < ε ∧ (∀ t ∈ F, t ∈ Icc a b ∧ T.IsGenericOver t univ) ∧
    ∀ w G, IsSmallShift ε w → T.IsShifted w G → (∀ t ∈ F, ∀ z, w (z, t) = 0) → G.IsFine →
      Θ.HasValue G a X b Y φ

/-- The composites, in their order, of morphisms that `S` allows for the steps of a movie. -/
def IsMovieValue
    (S : ∀ X Y : DrawnDiagram, MovieStep X.diagram Y.diagram → (Θ.obj X ⟶ Θ.obj Y) → Prop) :
    ∀ {D : LinkDiagram} {L : Link} {a : ℝ} {V : D.Drawing L} {D' : LinkDiagram} {L' : Link}
      {b : ℝ} {V' : D'.Drawing L'}, Movie T a V b V' →
        (Θ.obj ⟨L, D, V⟩ ⟶ Θ.obj ⟨L', D', V'⟩) → Prop
  | _, _, _, _, _, _, _, _, .nil _, φ => φ = 𝟙 _
  | _, _, _, _, _, _, _, _, .cons (W := W) (V' := V') init step _ _ _, φ =>
      ∃ ψ χ, IsMovieValue S init ψ ∧ S ⟨_, _, W⟩ ⟨_, _, V'⟩ step χ ∧ φ = ψ ≫ χ

variable {Θ T}

/-- The stretch of no length has the identity as stable value. -/
theorem IsStableValue.refl {t : ℝ} {X : DrawnDiagram} (h : T.IsSliceAt t X.link)
    (hgen : T.IsGenericOver t univ) : Θ.IsStableValue T t X t X (𝟙 _) := by
  refine ⟨{t}, 1 / 2, by norm_num, fun s hs => ?_, fun w G hw hG hfix _ =>
    .refl (hG.isSliceAt hw le_rfl (hfix t (Finset.mem_singleton_self t)) h)⟩
  obtain rfl := Finset.mem_singleton.1 hs
  exact ⟨⟨le_rfl, le_rfl⟩, hgen⟩

/-- Stretches that follow one another have the composite stable value. -/
theorem IsStableValue.trans {a b c : ℝ} {X Y Z : DrawnDiagram} {φ : Θ.obj X ⟶ Θ.obj Y}
    {ψ : Θ.obj Y ⟶ Θ.obj Z} (h : Θ.IsStableValue T a X b Y φ)
    (h' : Θ.IsStableValue T b Y c Z ψ) (hab : a ≤ b) (hbc : b ≤ c) :
    Θ.IsStableValue T a X c Z (φ ≫ ψ) := by
  obtain ⟨F, ε, hε, hF, hφ⟩ := h
  obtain ⟨F', ε', hε', hF', hψ⟩ := h'
  refine ⟨F ∪ F', min ε ε', lt_min hε hε', fun t ht => ?_, fun w G hw hG hfix hfine =>
    (hφ w G (hw.mono (min_le_left _ _)) hG (fun t ht => hfix t (Finset.mem_union_left _ ht))
      hfine).trans (hψ w G (hw.mono (min_le_right _ _)) hG
        (fun t ht => hfix t (Finset.mem_union_right _ ht)) hfine)⟩
  rcases Finset.mem_union.1 ht with ht | ht
  exacts [⟨⟨(hF t ht).1.1, (hF t ht).1.2.trans hbc⟩, (hF t ht).2⟩,
    ⟨⟨hab.trans (hF' t ht).1.1, (hF' t ht).1.2⟩, (hF' t ht).2⟩]

/-- If the morphisms of the steps are stable values, so are the composites of those of a
movie. -/
theorem IsMovieValue.isStableValue
    {S : ∀ X Y : DrawnDiagram, MovieStep X.diagram Y.diagram → (Θ.obj X ⟶ Θ.obj Y) → Prop}
    (hstep : ∀ {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} (V : D.Drawing L)
      (V' : D'.Drawing L') (step : MovieStep D D') χ, a < b → Icc a b ⊆ Icc 0 1 →
        T.IsSliceAt a L → T.IsSliceAt b L' → step.IsSweptOut T a b V V' →
        S ⟨L, D, V⟩ ⟨L', D', V'⟩ step χ →
        Θ.IsStableValue T a ⟨L, D, V⟩ b ⟨L', D', V'⟩ χ)
    {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}
    {J : Movie T a V b V'} (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L)
    (hgen : T.IsGenericOver a univ) {φ : Θ.obj ⟨L, D, V⟩ ⟶ Θ.obj ⟨L', D', V'⟩}
    (hφ : Θ.IsMovieValue T S J φ) : Θ.IsStableValue T a ⟨L, D, V⟩ b ⟨L', D', V'⟩ φ := by
  induction J with
  | nil V =>
    simp only [IsMovieValue] at hφ
    rw [hφ]
    exact IsStableValue.refl (X := ⟨_, _, V⟩) hL hgen
  | cons init step lt hs hsw ih =>
    simp only [IsMovieValue] at hφ
    obtain ⟨ψ, χ, hψ, hχ, rfl⟩ := hφ
    have hle := init.le
    have hm := hsw.isSliceAt_left
    exact (ih (fun t ht => hsub ⟨ht.1, ht.2.trans lt.le⟩) hL hgen hψ).trans
      (hstep _ _ step χ lt (fun t ht => hsub ⟨hle.trans ht.1, ht.2⟩) hm hs hsw hχ) hle lt.le

end ColumnTheory

end Canon.LinkCobordism
