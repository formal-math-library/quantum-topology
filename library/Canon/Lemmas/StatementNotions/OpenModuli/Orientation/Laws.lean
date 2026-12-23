/-
Laws of the orientations of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Degree
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairUnits
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Singular
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TotalSpace

/-!
# Laws of the orientations of families of surfaces

The orientations of surfaces that consist of two pieces are unique and associative, they can be
exchanged up to sign, and maps of surfaces respect them.

## Main statements

* `StatementNotions.OpenModuli.SurfaceFamily.IsPieces.exists_glues`
* `StatementNotions.OpenModuli.SurfaceFamily.Glues.assoc`
* `StatementNotions.OpenModuli.SurfaceFamily.Glues.carries`
-/

open ChainFactorization Set Topology Function DetCohomology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {n : ℕ} {α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ α₅ β₅ α₆ β₆ : OpenClosedBoundary L}
  {X : SurfaceFamily α₁ β₁ n} {Y : SurfaceFamily α₂ β₂ n} {Z : SurfaceFamily α₃ β₃ n}
  {V : SurfaceFamily α₄ β₄ n} {W : SurfaceFamily α₅ β₅ n} {T : SurfaceFamily α₆ β₆ n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
  {a : X.Orientation} {b : Y.Orientation} {c c' : Z.Orientation}

/-- The maps `φ` identify the members of `X` with those of `Y` and the outgoing collars. -/
structure IsPairIso (φ : ExtendedSimplex n → X.carrier → Y.carrier) : Prop where
  isEmbeddingFamily : IsEmbeddingFamily φ
  surjective : ∀ b, Surjective (φ b)
  mem_iff : ∀ b x, (∃ k z, X.outgoing k b z = x) ↔ ∃ k z, Y.outgoing k b z = φ b x

namespace IsPairIso

variable {φ : ExtendedSimplex n → X.carrier → Y.carrier}

theorem surjective_totalMap (h : IsPairIso φ) : Surjective (totalMap h.isEmbeddingFamily) := by
  rintro ⟨b, y⟩
  obtain ⟨x, rfl⟩ := h.surjective b y
  exact ⟨(b, x), rfl⟩

theorem mapsTo (h : IsPairIso φ) :
    MapsTo (totalMap h.isEmbeddingFamily) X.outgoingPart Y.outgoingPart :=
  fun q => (h.mem_iff q.1 q.2).1

theorem isQuis (h : IsPairIso φ) : (relRestrict (totalMap h.isEmbeddingFamily) h.mapsTo).IsQuis :=
  isQuis_relRestrict (isOpenEmbedding_totalMap _) h.surjective_totalMap fun q => h.mem_iff q.1 q.2

theorem carries_iff (h : IsPairIso φ) {a : X.Orientation} {b : Y.Orientation} :
    Carries φ a b ↔ b.map h.isQuis = a := by
  constructor
  · rintro ⟨f, hf, hf', e, rfl⟩
    obtain rfl : f = totalMap h.isEmbeddingFamily := ContinuousMap.ext e
    rfl
  · exact fun e => ⟨_, _, h.isQuis, fun _ => rfl, e⟩

end IsPairIso

/-- The surface `Z` consists of the pieces `X` and `Y`, and its cochains are an extension. -/
def IsPieces (i : ExtendedSimplex n → X.carrier → Z.carrier)
    (j : ExtendedSimplex n → Y.carrier → Z.carrier) : Prop :=
  ∃ (f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier))
    (g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier)),
    IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart f g ∧
      (∀ q, f q = (q.1, i q.1 q.2)) ∧ ∀ q, g q = (q.1, j q.1 q.2)

theorem IsPieces.exists_glues (h : IsPieces i j) (a : X.Orientation) (b : Y.Orientation) :
    ∃ c : Z.Orientation, Glues i j a b c := by
  obtain ⟨f, g, h, hf, hg⟩ := h
  obtain ⟨c, hc⟩ := Orientation.exists_isProduct h.isShortExact a b
  exact ⟨c, f, g, h, hf, hg, hc⟩

namespace Glues

theorem isPieces (h : Glues i j a b c) : IsPieces i j := by
  obtain ⟨f, g, h, hf, hg, -⟩ := h
  exact ⟨f, g, h, hf, hg⟩

theorem unique (h : Glues i j a b c) (h' : Glues i j a b c') : c = c' := by
  obtain ⟨f, g, h, hf, hg, hc⟩ := h
  obtain ⟨f', g', h', hf', hg', hc'⟩ := h'
  obtain rfl : f = f' := ContinuousMap.ext fun q => (hf q).trans (hf' q).symm
  obtain rfl : g = g' := ContinuousMap.ext fun q => (hg q).trans (hg' q).symm
  exact Orientation.eq_of_isProduct h.isShortExact hc hc'

theorem neg_left (h : Glues i j a b c) : Glues i j (-a) b (-c) := by
  obtain ⟨f, g, h, hf, hg, hc⟩ := h
  exact ⟨f, g, h, hf, hg, Orientation.isProduct_neg_left hc⟩

theorem neg_right (h : Glues i j a b c) : Glues i j a (-b) (-c) := by
  obtain ⟨f, g, h, hf, hg, hc⟩ := h
  exact ⟨f, g, h, hf, hg, Orientation.isProduct_neg_right hc⟩

section Assoc

variable {i₁ : ExtendedSimplex n → X.carrier → V.carrier}
  {j₁ : ExtendedSimplex n → Y.carrier → V.carrier} {k : ExtendedSimplex n → V.carrier → T.carrier}
  {l : ExtendedSimplex n → Z.carrier → T.carrier} {p : ExtendedSimplex n → Y.carrier → W.carrier}
  {q : ExtendedSimplex n → Z.carrier → W.carrier} {m : ExtendedSimplex n → W.carrier → T.carrier}
  {v : V.Orientation} {w : W.Orientation} {t : T.Orientation}

/-- The orientation of a surface that consists of three pieces does not depend on the order in which
they are glued. -/
theorem assoc (hv : Glues i₁ j₁ a b v) (ht : Glues k l v c t) (hw : Glues p q b c w)
    (h' : IsPieces (fun b => k b ∘ i₁ b) m) (hp : ∀ b y, m b (p b y) = k b (j₁ b y))
    (hq : ∀ b z, m b (q b z) = l b z) : Glues (fun b => k b ∘ i₁ b) m a w t := by
  obtain ⟨f₁, g₁, h₁, hf₁, hg₁, e₁⟩ := hv
  obtain ⟨f₂, g₂, h₂, hf₂, hg₂, e₂⟩ := ht
  obtain ⟨f₃, g₃, h₃, hf₃, hg₃, e₃⟩ := hw
  obtain ⟨f₄, g₄, h₄, hf₄, hg₄⟩ := h'
  obtain rfl : f₄ = f₂.comp f₁ := ContinuousMap.ext fun q => by
    rw [hf₄, ContinuousMap.comp_apply, hf₁, hf₂]
    rfl
  exact ⟨_, g₄, h₄, hf₄, hg₄, h₁.assoc h₂ h₃ h₄ (fun y => by rw [hf₃, hg₄, hg₁, hf₂, hp])
    (fun z => by rw [hg₃, hg₄, hg₂, hq]) e₁ e₂ e₃⟩

theorem assoc_symm (hv : Glues i₁ j₁ a b v) (hw : Glues p q b c w)
    (ht : Glues (fun b => k b ∘ i₁ b) m a w t) (h : IsPieces k l)
    (hp : ∀ b y, m b (p b y) = k b (j₁ b y)) (hq : ∀ b z, m b (q b z) = l b z) :
    Glues k l v c t := by
  obtain ⟨t', ht'⟩ := h.exists_glues v c
  rwa [ht.unique (hv.assoc ht' hw ht.isPieces hp hq)]

end Assoc

section Carries

variable {α₁' β₁' α₂' β₂' α₃' β₃' : OpenClosedBoundary L} {X' : SurfaceFamily α₁' β₁' n}
  {Y' : SurfaceFamily α₂' β₂' n} {Z' : SurfaceFamily α₃' β₃' n}
  {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
  {j' : ExtendedSimplex n → Y'.carrier → Z'.carrier} {a' : X'.Orientation} {b' : Y'.Orientation}
  {c' : Z'.Orientation} {φ : ExtendedSimplex n → X.carrier → X'.carrier}
  {ψ : ExtendedSimplex n → Y.carrier → Y'.carrier} {χ : ExtendedSimplex n → Z.carrier → Z'.carrier}

/-- Maps that respect the pieces carry the glued orientations. -/
theorem carries (h : Glues i j a b c) (h' : Glues i' j' a' b' c') (hφ : Carries φ a a')
    (hψ : Carries ψ b b') (hχ : IsPairIso χ) (hi : ∀ b x, χ b (i b x) = i' b (φ b x))
    (hj : ∀ b y, χ b (j b y) = j' b (ψ b y)) : Carries χ c c' := by
  obtain ⟨u, hu, hu', eu, rfl⟩ := hφ
  obtain ⟨v, hv, hv', ev, rfl⟩ := hψ
  obtain ⟨f, g, h, hf, hg, e⟩ := h
  obtain ⟨f', g', h', hf', hg', e'⟩ := h'
  refine hχ.carries_iff.2 (Orientation.eq_of_isProduct h.isShortExact ?_ e)
  refine (h'.isProduct_map_iff h hu' hv' hχ.isQuis (fun x => ?_) (fun y => ?_) a' b' c').2 e'
  · rw [hf, totalMap_apply, hf', eu, hi]
  · rw [hg, totalMap_apply, hg', ev, hj]

end Carries

end Glues

theorem carries_id (a : X.Orientation) : Carries (fun _ x => x) a a :=
  ⟨.id _, mapsTo_id _, Square.isQuis_id _, fun _ => rfl, Orientation.map_eq_self _ rfl a⟩

theorem IsPairIso.eq_of_carries {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsPairIso φ)
    {a : X.Orientation} {b b' : Y.Orientation} (hb : Carries φ a b) (hb' : Carries φ a b') :
    b = b' :=
  Orientation.map_injective h.isQuis ((h.carries_iff.1 hb).trans (h.carries_iff.1 hb').symm)

theorem IsPieces.comp (h : IsPieces i j) {p : ExtendedSimplex n → Z.carrier → T.carrier}
    (hp : IsPairIso p) : IsPieces (fun b => p b ∘ i b) fun b => p b ∘ j b := by
  obtain ⟨f, g, h, hf, hg⟩ := h
  exact ⟨_, _, h.comp (isOpenEmbedding_totalMap hp.isEmbeddingFamily) hp.surjective_totalMap
    fun q => hp.mem_iff q.1 q.2, fun q => by rw [ContinuousMap.comp_apply, hf]; rfl,
      fun q => by rw [ContinuousMap.comp_apply, hg]; rfl⟩

/-- The pieces of a surface are pieces of every surface identified with it. -/
theorem Glues.comp (h : Glues i j a b c) {p : ExtendedSimplex n → Z.carrier → T.carrier}
    (hp : IsPairIso p) {t : T.Orientation} (ht : Carries p c t) :
    Glues (fun b => p b ∘ i b) (fun b => p b ∘ j b) a b t := by
  obtain ⟨t', ht'⟩ := (h.isPieces.comp hp).exists_glues a b
  rwa [hp.eq_of_carries ht
    (h.carries ht' (carries_id a) (carries_id b) hp (fun _ _ => rfl) fun _ _ => rfl)]

/-- Acyclic first pieces with their standard orientation can be left out. -/
theorem IsPieces.glues_one_left_iff (h : IsPieces i j) (ha : a.IsOne) (hj : IsPairIso j) :
    Glues i j a b c ↔ Carries j b c := by
  obtain ⟨f, g, h, hf, hg⟩ := h
  obtain rfl : g = totalMap hj.isEmbeddingFamily := ContinuousMap.ext hg
  rw [hj.carries_iff, ← h.isProduct_one_left_iff ha hj.isQuis]
  constructor
  · rintro ⟨f', g', h', hf', hg', e⟩
    obtain rfl : f = f' := ContinuousMap.ext fun q => (hf q).trans (hf' q).symm
    obtain rfl : g' = totalMap hj.isEmbeddingFamily := ContinuousMap.ext hg'
    exact e
  · exact fun e => ⟨f, _, h, hf, hg, e⟩

/-- Acyclic second pieces with their standard orientation can be left out. -/
theorem IsPieces.glues_one_right_iff (h : IsPieces i j) (hb : b.IsOne) (hi : IsPairIso i) :
    Glues i j a b c ↔ Carries i a c := by
  obtain ⟨f, g, h, hf, hg⟩ := h
  obtain rfl : f = totalMap hi.isEmbeddingFamily := ContinuousMap.ext hf
  rw [hi.carries_iff, ← h.isProduct_one_right_iff hb hi.isQuis]
  constructor
  · rintro ⟨f', g', h', hf', hg', e⟩
    obtain rfl : g = g' := ContinuousMap.ext fun q => (hg q).trans (hg' q).symm
    obtain rfl : f' = totalMap hi.isEmbeddingFamily := ContinuousMap.ext hf'
    exact e
  · exact fun e => ⟨_, g, h, hf, hg, e⟩

/-- The standard orientations of acyclic pieces are glued to the standard one. -/
theorem IsPieces.glues_one_one (h : IsPieces i j) (ha : a.IsOne) (hb : b.IsOne) (hc : c.IsOne) :
    Glues i j a b c := by
  obtain ⟨f, g, h, hf, hg⟩ := h
  exact ⟨f, g, h, hf, hg, (h.isProduct_one_left_iff ha (isQuis_of_acyclic hc.1 hb.1)).2
    ((hc.map _).unique hb)⟩

theorem IsPairIso.carries_of_isOne {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    (h : IsPairIso φ) (ha : a.IsOne) (hb : b.IsOne) : Carries φ a b :=
  h.carries_iff.2 ((hb.map _).unique ha)

section Comap

variable {m : ℕ} (θ : Fin (m + 1) → Fin (n + 1))

/-- Pullbacks of glued orientations are glued. -/
theorem Glues.comap (h : Glues i j a b c)
    (h' : IsPieces (X := X.comap θ) (Y := Y.comap θ) (Z := Z.comap θ)
      (fun b => i (ExtendedSimplex.map θ b)) fun b => j (ExtendedSimplex.map θ b)) :
    Glues (X := X.comap θ) (Y := Y.comap θ) (Z := Z.comap θ)
      (fun b => i (ExtendedSimplex.map θ b)) (fun b => j (ExtendedSimplex.map θ b))
        (comapOrientation θ a) (comapOrientation θ b) (comapOrientation θ c) := by
  obtain ⟨f, g, h, hf, hg, e⟩ := h
  obtain ⟨f', g', h', hf', hg'⟩ := h'
  refine ⟨f', g', h', hf', hg', (h.isProduct_map_iff h' (X.isQuis_comapMap θ) (Y.isQuis_comapMap θ)
    (Z.isQuis_comapMap θ) (fun x => ?_) (fun y => ?_) a b c).2 e⟩
  · rw [hf', hf]
    rfl
  · rw [hg', hg]
    rfl

theorem IsPairIso.carries_comap {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsPairIso φ)
    (hab : Carries φ a b) : Carries (X := X.comap θ) (Y := Y.comap θ)
      (fun b => φ (ExtendedSimplex.map θ b)) (comapOrientation θ a) (comapOrientation θ b) := by
  have h' : IsPairIso (X := X.comap θ) (Y := Y.comap θ) fun b => φ (ExtendedSimplex.map θ b) :=
    ⟨h.isEmbeddingFamily.comap θ, fun _ => h.surjective _, fun _ => h.mem_iff _⟩
  rw [h'.carries_iff, ← h.carries_iff.1 hab, comapOrientation, comapOrientation,
    Orientation.map_map, Orientation.map_map]
  exact Orientation.map_congr _ _ rfl b

theorem carries_comap_id (a : X.Orientation) :
    Carries (X := X.comap id) (Y := X) (fun _ x => x) (comapOrientation id a) a :=
  ⟨X.comapMap id, X.mapsTo_comapMap id, X.isQuis_comapMap id,
    fun q => Prod.ext (simplexMap_id q.1) rfl, rfl⟩

end Comap

section Degree

theorem degree_eq_of_res (r : Res (relCoboundary X.outgoingPart)) :
    X.degree = r.1.cx.rk₀ - r.1.cx.rk₁ := by
  rw [degree, (relH0Equiv _).finrank_eq, (relH1Equiv _).finrank_eq]
  exact eulerChar_eq_of_res r

theorem IsPairIso.degree_eq {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsPairIso φ) :
    X.degree = Y.degree := by
  simp only [degree, (relH0Equiv _).finrank_eq, (relH1Equiv _).finrank_eq]
  exact (eulerChar_eq_of_isQuis h.isQuis).symm

theorem degree_comap {m : ℕ} (θ : Fin (m + 1) → Fin (n + 1)) (X : SurfaceFamily α₁ β₁ n) :
    (X.comap θ).degree = X.degree := by
  simp only [degree, (relH0Equiv _).finrank_eq, (relH1Equiv _).finrank_eq]
  exact (eulerChar_eq_of_isQuis (X.isQuis_comapMap θ)).symm

/-- The degree of a surface that consists of two pieces is the sum of their degrees. -/
theorem IsPieces.degree_eq (h : IsPieces i j) (a : X.Orientation) (b : Y.Orientation) :
    Z.degree = X.degree + Y.degree := by
  obtain ⟨f, g, h, -⟩ := h
  obtain ⟨ra⟩ := a.nonempty_res
  obtain ⟨rb⟩ := b.nonempty_res
  obtain ⟨A⟩ := Adapted.exists_adapted (a'' := rb.1) h.isShortExact ra.2
  rw [degree_eq_of_res ra, degree_eq_of_res rb,
    degree_eq_of_res ⟨A.approx, A.isQuis h.isShortExact ra.2 rb.2⟩]
  push_cast
  ring

/-- The sign of an exchange. -/
theorem sign_smul_toLine (ra : Res (relCoboundary X.outgoingPart))
    (rb : Res (relCoboundary Y.outgoingPart)) (c : Z.Orientation) :
    ((-1) ^ ((ra.1.cx.rk₀ + ra.1.cx.rk₁) * (rb.1.cx.rk₀ + rb.1.cx.rk₁)) : ℤ) • c.toLine =
      (if Even (X.degree * Y.degree) then c else -c).toLine := by
  have h : Even (X.degree * Y.degree) ↔
      Even ((ra.1.cx.rk₀ + ra.1.cx.rk₁) * (rb.1.cx.rk₀ + rb.1.cx.rk₁)) := by
    rw [degree_eq_of_res ra, degree_eq_of_res rb]
    simp only [Int.even_mul, Int.even_sub, Nat.even_mul, Nat.even_add, Int.even_coe_nat]
  split_ifs with hc
  · rw [(h.1 hc).neg_one_pow, one_smul]
  · rw [(Nat.not_even_iff_odd.1 (h.not.1 hc)).neg_one_pow, neg_one_smul, Orientation.toLine_neg]

/-- The summands of a disjoint union can be exchanged, up to sign. -/
theorem Glues.swap (h : Glues i j a b c) (h' : IsPieces j i) :
    Glues j i b a (if Even (X.degree * Y.degree) then c else -c) := by
  obtain ⟨f, g, h, hf, hg, e⟩ := h
  obtain ⟨g', f', h', hg', hf'⟩ := h'
  obtain rfl : f = f' := ContinuousMap.ext fun q => (hf q).trans (hf' q).symm
  obtain rfl : g = g' := ContinuousMap.ext fun q => (hg q).trans (hg' q).symm
  obtain ⟨ra⟩ := a.nonempty_res
  obtain ⟨rb⟩ := b.nonempty_res
  refine ⟨g, f, h', hg, hf, ?_⟩
  rw [← sign_smul_toLine ra rb]
  exact h.swap h' ra rb e

end Degree

section Interchange

variable {α₁' β₁' α₂' β₂' α₃' β₃' : OpenClosedBoundary L} {X' : SurfaceFamily α₁' β₁' n}
  {Y' : SurfaceFamily α₂' β₂' n} {Z' : SurfaceFamily α₃' β₃' n}
  {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
  {j' : ExtendedSimplex n → Y'.carrier → Z'.carrier} {k : ExtendedSimplex n → Z.carrier → T.carrier}
  {k' : ExtendedSimplex n → Z'.carrier → T.carrier} {p : ExtendedSimplex n → X.carrier → V.carrier}
  {p' : ExtendedSimplex n → X'.carrier → V.carrier} {q : ExtendedSimplex n → Y.carrier → W.carrier}
  {q' : ExtendedSimplex n → Y'.carrier → W.carrier} {r : ExtendedSimplex n → V.carrier → T.carrier}
  {s : ExtendedSimplex n → W.carrier → T.carrier} {x : X.Orientation} {x' : X'.Orientation}
  {y : Y.Orientation} {y' : Y'.Orientation} {z : Z.Orientation} {z' : Z'.Orientation}
  {v : V.Orientation} {w : W.Orientation} {t : T.Orientation}

/-- The orientations of a surface that consists of four pieces, glued in two orders, differ by the
sign of the exchange of the middle pieces. -/
theorem Glues.interchange (hz : Glues j i y x z) (hz' : Glues j' i' y' x' z')
    (ht : Glues k k' z z' t) (hv : Glues p p' x x' v) (hw : Glues q q' y y' w) (h : IsPieces s r)
    (e₁ : ∀ b x, r b (p b x) = k b (i b x)) (e₂ : ∀ b x, r b (p' b x) = k' b (i' b x))
    (e₃ : ∀ b y, s b (q b y) = k b (j b y)) (e₄ : ∀ b y, s b (q' b y) = k' b (j' b y)) :
    Glues s r w v (if Even (Y'.degree * X.degree) then t else -t) := by
  obtain ⟨gj, gi, h₂, hj, hi, f₂⟩ := hz
  obtain ⟨gj', gi', h₃, hj', hi', f₃⟩ := hz'
  obtain ⟨gk, gk', h₁, hk, hk', f₁⟩ := ht
  obtain ⟨gp, gp', h₆, hp, hp', f₆⟩ := hv
  obtain ⟨gq, gq', h₅, hq, hq', f₅⟩ := hw
  obtain ⟨gs, gr, h₄, hs, hr⟩ := h
  obtain ⟨t', f₄⟩ := Orientation.exists_isProduct h₄.isShortExact w v
  obtain ⟨ra⟩ := x.nonempty_res
  obtain ⟨rb⟩ := y'.nonempty_res
  refine ⟨gs, gr, h₄, hs, hr, ?_⟩
  have := h₁.interchange h₂ h₃ h₄ h₅ h₆ (fun x => by rw [hp, hr, hi, hk, e₁])
    (fun x => by rw [hp', hr, hi', hk', e₂]) (fun y => by rw [hq, hs, hj, hk, e₃])
    (fun y => by rw [hq', hs, hj', hk', e₄]) ra rb f₁ f₂ f₃ f₄ f₅ f₆
  rw [mul_comm, ← sign_smul_toLine ra rb, ← this]
  exact f₄

end Interchange

end StatementNotions.OpenModuli.SurfaceFamily
