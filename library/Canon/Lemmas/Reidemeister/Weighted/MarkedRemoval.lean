/-
The reductions of marked codes under the moves that remove crossings.
-/
import Canon.Lemmas.Reidemeister.Weighted.Marked

/-!
# Marked codes with crossings removed

When crossings are removed from a marked code and neither code loses a crossing with a marker,
the paths along the strand correspond, and the reductions differ by weighted moves: a renaming,
the removal of a kink or of a bigon of the link, or nothing when the link passes over the strand
at a bigon.

## Main definitions and results

* `Reidemeister.Markers.Joined`: two marked codes have paths together and their reductions are
  joined by weighted moves among reductions.
* `Reidemeister.LabelledCode.IsRemoval`: a labelled code is another one with crossings removed.
* `Reidemeister.Markers.joined_of_isRemoval_nil`, `Reidemeister.Markers.joined_of_kink`,
  `Reidemeister.Markers.joined_of_bigon`.
-/

namespace Reidemeister

variable {Λ : Type*}

/-- The labelled code `X₀` is the code `X` with the crossings of `ys` removed, its crossings named
by `f` and its passages labelled as in `X`. -/
structure LabelledCode.IsRemoval (X₀ X : LabelledCode Λ) (f : Fin X₀.n → Fin X.n)
    (ys : List (Fin X.n)) : Prop where
  /-- The removed crossings are different. -/
  nodup : ys.Nodup
  /-- The code. -/
  embeds : X₀.code.Embeds (X.code.killList ys) f
  /-- The crossings left are those outside the list. -/
  range : ∀ c, c ∈ ys ↔ ∀ c₀, f c₀ ≠ c
  /-- The labels. -/
  label : ∀ q, X₀.label q = X.label (f q.1, q.2)

/-- A weighted code that is another one with a kink of weight zero removed is related to it by a
move. -/
theorem WeightedMove.of_kink {A : Type*} [AddCommGroup A] {W₀ W : WeightedCode A}
    {f : Fin W₀.n → Fin W.n} {x : Fin W.n} {u : Bool} (hu : W.code.nxt (x, u) = (x, !u))
    (hz : W.weight (x, u) = 0) (he : W₀.code.Embeds (W.code.kill x) f)
    (hf : ∀ b, b = x ↔ ∀ c, f c ≠ b)
    (hw : ∀ q, W₀.weight q = W.code.killWeight W.weight x (f q.1, q.2))
    (hL : W₀.loopWeight = W.loopWeight + W.code.killLoopWeight W.weight x) :
    WeightedMove W₀ W := by
  obtain ⟨n₀, G₀, hG₀, ω₀, L₀, hL₀⟩ := W₀
  obtain ⟨n, G, hG, ω, L, hLc⟩ := W
  dsimp only at hu hz he hf hw hL ⊢
  rw [WeightedCode.mk_congr (hG := hG₀) (hG' := hG₀) (hL := hL₀) (hL' := hL ▸ hL₀)
    rfl (funext hw) hL]
  exact WeightedMove.kink G₀ hG₀ G hG ω L hLc f x u hu hz _ he hf

/-- A weighted code that is another one with a bigon of weight zero removed is related to it by a
move. -/
theorem WeightedMove.of_bigon {A : Type*} [AddCommGroup A] {W₀ W : WeightedCode A}
    {f : Fin W₀.n → Fin W.n} {x y : Fin W.n} {par : Bool} (hs : W.code.sgn x ≠ W.code.sgn y)
    (hu : W.code.nxt (x, true) = (y, true))
    (hl : if par then W.code.nxt (x, false) = (y, false) else W.code.nxt (y, false) = (x, false))
    (hzu : W.weight (x, true) = 0) (hzl : W.weight (if par then x else y, false) = 0)
    (he : W₀.code.Embeds ((W.code.kill y).kill x) f)
    (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b)
    (hw : ∀ q, W₀.weight q =
      (W.code.kill y).killWeight (W.code.killWeight W.weight y) x (f q.1, q.2))
    (hL : W₀.loopWeight = W.loopWeight + W.code.killLoopWeight W.weight y +
      (W.code.kill y).killLoopWeight (W.code.killWeight W.weight y) x) :
    WeightedMove W₀ W := by
  obtain ⟨n₀, G₀, hG₀, ω₀, L₀, hL₀⟩ := W₀
  obtain ⟨n, G, hG, ω, L, hLc⟩ := W
  dsimp only at hs hu hl hzu hzl he hf hw hL ⊢
  rw [WeightedCode.mk_congr (hG := hG₀) (hG' := hG₀) (hL := hL₀) (hL' := hL ▸ hL₀)
    rfl (funext hw) hL]
  exact WeightedMove.bigon G₀ hG₀ G hG ω L hLc f x y par hs hu hl hzu hzl _ he hf

namespace Markers

variable [DecidableEq Λ] (μ : Markers Λ)

/-- Two marked codes have paths along the strand together, and their reductions are joined by
weighted moves among reductions. -/
def Joined (X Y : LabelledCode Λ) : Prop :=
  ((∃ l, μ.IsHitPath X l) ↔ ∃ l, μ.IsHitPath Y l) ∧
    ∀ X' Y', μ.Reduced X X' → μ.Reduced Y Y' → μ.ReducedChain X' Y'

variable {μ}

omit [DecidableEq Λ] in
/-- The passages of a path are the lower passages of crossings of the link over the strand. -/
theorem IsHitPath.mem {X : LabelledCode Λ} (hX : μ.Marks X) {l : List (Fin X.n × Bool)}
    (h : μ.IsHitPath X l) {p : Fin X.n × Bool} (hp : p ∈ l) :
    p.2 = false ∧ X.label p = μ.U := by
  obtain ⟨a, b, ⟨haV, -⟩, -, hpath, -, hlink⟩ := h
  have hU : ∀ {s e : Fin X.n × Bool} {l : List (Fin X.n × Bool)}, IsPath X.code.nxt s e l →
      X.label s = μ.U → ∀ r ∈ l, X.label r = μ.U := by
    intro s e l hl hs
    induction l generalizing s with
    | nil => simp
    | cons r l ih =>
      have hr : X.label r = μ.U := by rw [← hl.1, X.label_nxt, hs]
      exact fun r' hr' => (List.mem_cons.1 hr').elim (fun e' => e' ▸ hr) fun h' => ih hl.2 hr r' h'
  have ha : X.label (a, false) = μ.U := by
    rcases hX.kind a with h | h | h
    · exact absurd haV h.1.2.1
    · exact h.2
    · exact h.2
  have hpU := hU hpath ha p hp
  refine ⟨?_, hpU⟩
  obtain ⟨c, d⟩ := p
  cases d
  · rfl
  · exact absurd hpU (hlink _ hp).1

/-- The weights vanish on the crossings of the link. -/
theorem hitWeight_eq_zero {X : LabelledCode Λ} (hX : μ.Marks X) {l : List (Fin X.n × Bool)}
    (hl : μ.IsHitPath X l) {q : Fin X.n × Bool} (hq : μ.IsLinkCrossing X.label q.1) :
    μ.hitWeight X l q = 0 := by
  have h0 : altSign l (q.1, false) = 0 :=
    altSign_of_notMem fun h => hq.2.1 (hl.mem hX h).2
  unfold hitWeight
  rw [if_pos hq.1, h0, ite_self]
  rfl

/-- The lower passages have weight zero at the crossings of the link over the strand. -/
theorem hitWeight_false {X : LabelledCode Λ} {l : List (Fin X.n × Bool)} {c : Fin X.n}
    (hc : μ.IsLink (X.label (c, true))) : μ.hitWeight X l (c, false) = 0 := by
  unfold hitWeight
  rw [if_pos hc, if_neg (by simp)]
  rfl

variable {X₀ X : LabelledCode Λ} {f : Fin X₀.n → Fin X.n} {ys : List (Fin X.n)}

omit [DecidableEq Λ] in
/-- A removal between marked codes removes no crossing with a marker. -/
theorem isLink_of_isRemoval (h : X₀.IsRemoval X f ys) (hX₀ : μ.Marks X₀) (hX : μ.Marks X)
    {c : Fin X.n} (hc : c ∈ ys) : μ.IsLink (X.label (c, true)) := by
  rcases hX.kind c with hk | hk | ⟨hk, -⟩
  · exact hk.1
  · exact hk.1
  · exfalso
    obtain ⟨c₀, ⟨h1, h2⟩, -⟩ := hX₀.marker _ hk (X.code.sgn c)
    rw [h.label] at h1
    have h2' : X.code.sgn (f c₀) = X.code.sgn c := by
      rw [← h2, ← h.embeds.2.2.1 c₀, GaussCode.killList_sgn]
    exact (h.range c).1 hc c₀ ((hX.marker _ hk _).unique ⟨h1, h2'⟩ ⟨rfl, rfl⟩)

/-- The crossings to be forgotten correspond. -/
theorem mem_auxList_iff_of_isRemoval (h : X₀.IsRemoval X f ys) (c₀ : Fin X₀.n) :
    c₀ ∈ μ.auxList X₀ ↔ f c₀ ∈ μ.auxList X := by
  rw [mem_auxList, mem_auxList, IsLinkCrossing, IsLinkCrossing, h.label, h.label]

omit [DecidableEq Λ] in
/-- **Paths under a removal.**  A path of the smaller code is a path of the larger one with the
removed passages left out, and the larger code has a path when the smaller one has. -/
theorem exists_hitPath_iff (h : X₀.IsRemoval X f ys) (hX₀ : μ.Marks X₀) (hX : μ.Marks X) :
    ((∃ l, μ.IsHitPath X₀ l) ↔ ∃ l, μ.IsHitPath X l) ∧
      ∀ l₀ l, μ.IsHitPath X₀ l₀ → μ.IsHitPath X l →
        (l.filter fun p => p.1 ∉ ys) = l₀.map fun p => (f p.1, p.2) := by
  obtain ⟨hfi, hfn, hfs, -⟩ := h.embeds
  set g : Fin X₀.n × Bool → Fin X.n × Bool := fun p => (f p.1, p.2) with hgdef
  have hgi : Function.Injective g := fun p q e =>
    Prod.ext (hfi (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have hσ : ∀ p, skipList X.code.nxt (GaussCode.passagesOf ys) (g p) = g (X₀.code.nxt p) := by
    intro p
    rw [← GaussCode.killList_nxt]
    exact hfn p
  have hsgn : ∀ c₀, X.code.sgn (f c₀) = X₀.code.sgn c₀ := fun c₀ => by
    rw [← hfs c₀, GaussCode.killList_sgn]
  -- the marker crossings of the two codes
  have hout : ∀ {c : Fin X.n} {a : Λ}, a = μ.V ∨ a = μ.W → X.label (c, true) = a →
      ((c, false) : Fin X.n × Bool) ∉ GaussCode.passagesOf ys := by
    intro c a ha hc hm
    have hl := isLink_of_isRemoval h hX₀ hX (GaussCode.mem_passagesOf.1 hm)
    rw [hc] at hl
    rcases ha with rfl | rfl
    · exact hl.2.1 rfl
    · exact hl.2.2 rfl
  have hback : ∀ {c : Fin X.n} {a : Λ}, a = μ.V ∨ a = μ.W → X.label (c, true) = a →
      ∀ b, X.code.sgn c = b → ∃ c₀, f c₀ = c ∧ X₀.label (c₀, true) = a ∧ X₀.code.sgn c₀ = b := by
    intro c a ha hc b hb
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, f c₀ = c := by
      by_contra hno
      exact hout ha hc (GaussCode.mem_passagesOf.2 ((h.range c).2 fun c₀ e => hno ⟨c₀, e⟩))
    exact ⟨c₀, hc₀, by rw [h.label, hc₀]; exact hc, by rw [← hsgn, hc₀]; exact hb⟩
  -- from the larger code to the smaller one
  have down : ∀ l, μ.IsHitPath X l → ∃ l₀, μ.IsHitPath X₀ l₀ ∧
      (l.filter fun p => p.1 ∉ ys) = l₀.map g := by
    rintro l ⟨a, b, ⟨haV, has⟩, ⟨hbW, hbs⟩, hp, hl, hlink⟩
    have hp' := hp.skipList hl (hout (Or.inl rfl) haV) (hout (Or.inr rfl) hbW)
    simp only [GaussCode.mem_passagesOf] at hp'
    obtain ⟨a₀, rfl, ha₀⟩ := hback (Or.inl rfl) haV _ has
    obtain ⟨b₀, rfl, hb₀⟩ := hback (Or.inr rfl) hbW _ hbs
    obtain ⟨l₀, he, hp₀⟩ := IsPath.exists_map hσ hgi (s₀ := (a₀, false)) (e₀ := (b₀, false)) hp'
    have hmem : ∀ p ∈ l₀, g p ∈ l := fun p hp => by
      have : g p ∈ l.filter fun p => p.1 ∉ ys :=
        he ▸ List.mem_map_of_mem hp
      exact (List.mem_filter.1 this).1
    refine ⟨l₀, ⟨a₀, b₀, ha₀, hb₀, hp₀, fun hm => hl (hmem _ hm), fun p hp => ?_⟩, he⟩
    rw [h.label]
    exact hlink _ (hmem p hp)
  -- from the smaller code to the larger one
  have up : ∀ l₀, μ.IsHitPath X₀ l₀ → ∃ l, μ.IsHitPath X l := by
    rintro l₀ ⟨a₀, b₀, ⟨haV, has⟩, ⟨hbW, hbs⟩, hp₀, hl₀, hlink⟩
    have haV' : X.label (f a₀, true) = μ.V := (h.label (a₀, true)).symm.trans haV
    have hbW' : X.label (f b₀, true) = μ.W := (h.label (b₀, true)).symm.trans hbW
    have hl₀' : g (b₀, false) ∉ l₀.map g := fun hm => hl₀ ((List.mem_map_of_injective hgi).1 hm)
    obtain ⟨l, hp, hl⟩ := IsPath.exists_of_skipList (σ := X.code.nxt) (hp₀.map hσ) hl₀'
      (hout (Or.inl rfl) haV') (hout (Or.inr rfl) hbW')
    have he := (hp.skipList hl (hout (Or.inl rfl) haV') (hout (Or.inr rfl) hbW')).unique
      (fun hm => hl (List.mem_filter.1 hm).1) (hp₀.map hσ) hl₀'
    refine ⟨l, f a₀, f b₀, ⟨haV', (hsgn a₀).trans has⟩, ⟨hbW', (hsgn b₀).trans hbs⟩, hp, hl,
      fun p hp => ?_⟩
    by_cases hpy : p ∈ GaussCode.passagesOf ys
    · exact isLink_of_isRemoval h hX₀ hX (GaussCode.mem_passagesOf.1 hpy)
    · obtain ⟨p₀, hp₀', rfl⟩ : ∃ p₀, p₀ ∈ l₀ ∧ g p₀ = p := by
        have : p ∈ l₀.map g := by
          rw [← he]
          exact List.mem_filter.2 ⟨hp, by simpa using hpy⟩
        simpa using this
      have := hlink p₀ hp₀'
      rwa [h.label] at this
  refine ⟨⟨fun ⟨l₀, h₀⟩ => up l₀ h₀, fun ⟨l, hl⟩ => ⟨_, (down l hl).choose_spec.1⟩⟩,
    fun l₀ l h₀ hl => ?_⟩
  obtain ⟨l₀', h₀', he⟩ := down l hl
  rwa [h₀.unique hX₀ h₀']

/-- **Removal of crossings of the link.**  The reduction of the smaller code is that of the larger
one with the same crossings removed, and its weights are carried along. -/
theorem exists_embeds_of_link (h : X₀.IsRemoval X f ys) (hX₀ : μ.Marks X₀) (hX : μ.Marks X)
    (hlink : ∀ c ∈ ys, μ.IsLinkCrossing X.label c) {W₀ W : WeightedCode ℤ}
    {l₀ : List (Fin X₀.n × Bool)} {g₀ : Fin W₀.n → Fin X₀.n} (hl₀ : μ.IsHitPath X₀ l₀)
    (hg₀ : X₀.code.IsReduct (μ.hitWeight X₀ l₀) (μ.auxList X₀) W₀ g₀)
    {l : List (Fin X.n × Bool)} {g : Fin W.n → Fin X.n} (hl : μ.IsHitPath X l)
    (hg : X.code.IsReduct (μ.hitWeight X l) (μ.auxList X) W g)
    {zs : List (Fin W.n)} (hzs : zs.Nodup) (hmem : ∀ a, a ∈ zs ↔ g a ∈ ys) :
    ∃ f' : Fin W₀.n → Fin W.n, W₀.code.Embeds (W.code.killList zs) f' ∧
      (∀ a, a ∈ zs ↔ ∀ a₀, f' a₀ ≠ a) ∧
      (∀ q, W₀.weight q = W.code.killListWeight W.weight zs (f' q.1, q.2)) ∧
      W₀.loopWeight = W.loopWeight + W.code.killListLoopWeight W.weight zs := by
  obtain ⟨hfi, -⟩ := h.embeds
  have hfilter : l = l₀.map fun p => (f p.1, p.2) := by
    rw [← (exists_hitPath_iff h hX₀ hX).2 l₀ l hl₀ hl]
    refine (List.filter_eq_self.2 fun p hp => ?_).symm
    simpa using fun hm => (hlink _ hm).2.1 (by
      obtain ⟨c, d⟩ := p
      obtain ⟨rfl, hU⟩ := hl.mem hX hp
      exact hU)
  have hzero := skipListWeight_of_eq_zero X.code.nxt (μ.hitWeight X l)
    (l := GaussCode.passagesOf ys)
    fun q hq => hitWeight_eq_zero hX hl (hlink _ (GaussCode.mem_passagesOf.1 hq))
  have hω : ∀ q, μ.hitWeight X₀ l₀ q =
      X.code.killListWeight (μ.hitWeight X l) ys (f q.1, q.2) := fun q => by
    rw [GaussCode.killListWeight, hzero.1]
    unfold hitWeight
    rw [h.label, hfilter]
    rw [altSign_map (g := fun p : Fin X₀.n × Bool => (f p.1, p.2))
      (fun p q e => Prod.ext (hfi (congrArg Prod.fst e :)) (congrArg Prod.snd e :))
      l₀ (q.1, false)]
  obtain ⟨f', he, hr, -, hw, hL⟩ := hg₀.exists_embeds hg (f := f) (ys := ys) h.nodup h.embeds
    h.range hω hzero.2 (mem_auxList_iff_of_isRemoval h) hzs hmem
  exact ⟨f', he, hr, hw, hL⟩

/-- **Renaming the crossings** joins the reductions. -/
theorem joined_of_isRemoval_nil (h : X₀.IsRemoval X f []) (hX₀ : μ.Marks X₀) (hX : μ.Marks X) :
    μ.Joined X₀ X := by
  refine ⟨(exists_hitPath_iff h hX₀ hX).1, fun W₀ W hW₀ hW => ?_⟩
  refine Relation.EqvGen.rel _ _ ⟨?_, ⟨X₀, hX₀, hW₀⟩, ⟨X, hX, hW⟩⟩
  obtain ⟨l₀, g₀, hl₀, hg₀⟩ := hW₀
  obtain ⟨l, g, hl, hg⟩ := hW
  obtain ⟨f', he, hr, hw, hL⟩ := exists_embeds_of_link h hX₀ hX (by simp) hl₀ hg₀ hl hg
    (zs := []) List.nodup_nil (by simp)
  refine WeightedMove.of_embeds he (fun a => ?_) hw (by simpa using hL)
  by_contra hno
  exact absurd ((hr a).2 fun a₀ e => hno ⟨a₀, e⟩) (by simp)

/-- The successor and the weight of a reduced code at two adjacent passages of the link. -/
theorem reduct_nxt {W : WeightedCode ℤ} {l : List (Fin X.n × Bool)} {g : Fin W.n → Fin X.n}
    (hg : X.code.IsReduct (μ.hitWeight X l) (μ.auxList X) W g) {a b : Fin W.n × Bool}
    (hab : X.code.nxt (g a.1, a.2) = (g b.1, b.2)) :
    W.code.nxt a = b ∧ W.weight a = (μ.hitWeight X l (g a.1, a.2)).1 := by
  have ha : ((g a.1, a.2) : Fin X.n × Bool) ∉ GaussCode.passagesOf (μ.auxList X) :=
    fun hm => hg.name_notMem a.1 (GaussCode.mem_passagesOf.1 hm)
  have hb : X.code.nxt (g a.1, a.2) ∉ GaussCode.passagesOf (μ.auxList X) := by
    rw [hab]
    exact fun hm => hg.name_notMem b.1 (GaussCode.mem_passagesOf.1 hm)
  have h1 := hg.nxt a
  have h2 := hg.weight a
  rw [GaussCode.killList_nxt, skipList_apply_of_notMem _ ha hb, hab] at h1
  rw [GaussCode.killListWeight, skipListWeight_apply_of_notMem _ _ ha hb] at h2
  exact ⟨Prod.ext (hg.injective (congrArg Prod.fst h1).symm) (congrArg Prod.snd h1 :).symm,
    (congrArg Prod.fst h2).symm⟩

/-- **A kink** joins the reductions. -/
theorem joined_of_kink {x : Fin X.n} {u : Bool} (h : X₀.IsRemoval X f [x]) (hX₀ : μ.Marks X₀)
    (hX : μ.Marks X) (hu : X.code.nxt (x, u) = (x, !u)) : μ.Joined X₀ X := by
  refine ⟨(exists_hitPath_iff h hX₀ hX).1, fun W₀ W hW₀ hW => ?_⟩
  refine Relation.EqvGen.rel _ _ ⟨?_, ⟨X₀, hX₀, hW₀⟩, ⟨X, hX, hW⟩⟩
  obtain ⟨l₀, g₀, hl₀, hg₀⟩ := hW₀
  obtain ⟨l, g, hl, hg⟩ := hW
  have hlab : X.label (x, false) = X.label (x, true) := by
    have := X.label_nxt (x, u)
    rw [hu] at this
    cases u <;> simpa [eq_comm] using this
  have hxt := isLink_of_isRemoval h hX₀ hX (List.mem_singleton_self x)
  have hx : μ.IsLinkCrossing X.label x := ⟨hxt, by rw [hlab]; exact hxt⟩
  obtain ⟨x', rfl⟩ := hg.exists_name (c := x) (by rw [mem_auxList, not_not]; exact hx)
  obtain ⟨hnx, hwx⟩ := reduct_nxt hg (a := (x', u)) (b := (x', !u)) hu
  obtain ⟨f', he, hr, hw, hL⟩ := exists_embeds_of_link h hX₀ hX
    (fun c hc => List.mem_singleton.1 hc ▸ hx) hl₀ hg₀ hl hg
    (zs := [x']) (List.nodup_singleton x') (fun a => by simp [hg.injective.eq_iff])
  simp only [GaussCode.killList_cons, GaussCode.killList_nil] at he
  simp only [GaussCode.killListWeight_cons, GaussCode.killListWeight_nil,
    GaussCode.killListLoopWeight_cons, GaussCode.killListLoopWeight_nil, GaussCode.killList_nil,
    zero_add] at hw hL
  exact WeightedMove.of_kink hnx (hwx.trans (congrArg Prod.fst (hitWeight_eq_zero hX hl hx))) he
    (fun c => by simpa using hr c) hw hL

/-- **A bigon** joins the reductions: it is a bigon of the link, or the link passes over the
strand there and both codes have the same reduction. -/
theorem joined_of_bigon {x y : Fin X.n} {par : Bool} (h : X₀.IsRemoval X f [x, y])
    (hX₀ : μ.Marks X₀) (hX : μ.Marks X) (hs : X.code.sgn x ≠ X.code.sgn y)
    (hu : X.code.nxt (x, true) = (y, true))
    (hl' : if par then X.code.nxt (x, false) = (y, false) else X.code.nxt (y, false) = (x, false)) :
    μ.Joined X₀ X := by
  refine ⟨(exists_hitPath_iff h hX₀ hX).1, fun W₀ W hW₀ hW => ?_⟩
  refine Relation.EqvGen.rel _ _ ⟨?_, ⟨X₀, hX₀, hW₀⟩, ⟨X, hX, hW⟩⟩
  obtain ⟨l₀, g₀, hl₀, hg₀⟩ := hW₀
  obtain ⟨l, g, hl, hg⟩ := hW
  have hxy : x ≠ y := fun e => hs (congrArg X.code.sgn e)
  have hxt := isLink_of_isRemoval h hX₀ hX (c := x) (by simp)
  have hyt := isLink_of_isRemoval h hX₀ hX (c := y) (by simp)
  have hlab : X.label (x, false) = X.label (y, false) := by
    cases par
    · exact (congrArg X.label (show X.code.nxt (y, false) = (x, false) from hl')).symm.trans
        (X.label_nxt _)
    · exact ((congrArg X.label (show X.code.nxt (x, false) = (y, false) from hl')).symm.trans
        (X.label_nxt _)).symm
  by_cases hxU : μ.IsLink (X.label (x, false))
  · -- a bigon of the link
    have hx : μ.IsLinkCrossing X.label x := ⟨hxt, hxU⟩
    have hy : μ.IsLinkCrossing X.label y := ⟨hyt, hlab ▸ hxU⟩
    obtain ⟨x', rfl⟩ := hg.exists_name (c := x) (by rw [mem_auxList, not_not]; exact hx)
    obtain ⟨y', rfl⟩ := hg.exists_name (c := y) (by rw [mem_auxList, not_not]; exact hy)
    have hxy' : x' ≠ y' := fun e => hxy (congrArg g e)
    obtain ⟨hn1, hw1⟩ := reduct_nxt hg (a := (x', true)) (b := (y', true)) hu
    have h2 : (if par then W.code.nxt (x', false) = (y', false)
          else W.code.nxt (y', false) = (x', false)) ∧
        W.weight (if par then x' else y', false) = 0 := by
      cases par
      · exact ⟨(reduct_nxt hg (a := (y', false)) (b := (x', false)) hl').1,
          (reduct_nxt hg (a := (y', false)) (b := (x', false)) hl').2.trans
            (congrArg Prod.fst (hitWeight_eq_zero hX hl hy))⟩
      · exact ⟨(reduct_nxt hg (a := (x', false)) (b := (y', false)) hl').1,
          (reduct_nxt hg (a := (x', false)) (b := (y', false)) hl').2.trans
            (congrArg Prod.fst (hitWeight_eq_zero hX hl hx))⟩
    have hsW : W.code.sgn x' ≠ W.code.sgn y' := by rw [← hg.sgn, ← hg.sgn]; exact hs
    obtain ⟨f', he, hr, hw, hL⟩ := exists_embeds_of_link h hX₀ hX
      (fun c hc => by rcases List.mem_cons.1 hc with rfl | hc
                      · exact hx
                      · exact List.mem_singleton.1 hc ▸ hy) hl₀ hg₀ hl hg
      (zs := [x', y']) (by simp [hxy']) (fun a => by simp [hg.injective.eq_iff])
    simp only [GaussCode.killList_cons, GaussCode.killList_nil] at he
    simp only [GaussCode.killListWeight_cons, GaussCode.killListWeight_nil,
      GaussCode.killListLoopWeight_cons, GaussCode.killListLoopWeight_nil, GaussCode.killList_cons,
      GaussCode.killList_nil, zero_add, ← add_assoc] at hw hL
    have hz1 : W.weight (x', true) = 0 :=
      hw1.trans (congrArg Prod.fst (hitWeight_eq_zero hX hl hx))
    exact WeightedMove.of_bigon hsW hn1 h2.1 hz1 h2.2 he (fun c => by simpa using hr c) hw hL
  · -- the link passes over the strand
    have hUx : X.label (x, false) = μ.U := by
      rcases hX.kind x with hk | hk | hk
      · exact absurd hk.2 hxU
      · exact hk.2
      · exact hk.2
    set p₁ : Fin X.n × Bool := (if par then x else y, false) with hp₁
    set p₂ : Fin X.n × Bool := (if par then y else x, false) with hp₂
    have h12 : X.code.nxt p₁ = p₂ := by cases par <;> exact hl'
    obtain ⟨a, b, ⟨haV, has⟩, ⟨hbW, hbs⟩, hpath, hbl, hlinkl⟩ := id hl
    have hne : ∀ {c : Fin X.n} {m : Λ}, m = μ.V ∨ m = μ.W → X.label (c, true) = m →
        c ≠ x ∧ c ≠ y := by
      intro c m hm hc
      constructor <;> rintro rfl
      · rcases hm with rfl | rfl
        · exact hxt.2.1 hc
        · exact hxt.2.2 hc
      · rcases hm with rfl | rfl
        · exact hyt.2.1 hc
        · exact hyt.2.2 hc
    have hp1a : p₁ ≠ (a, false) := fun e => by
      cases par
      · exact (hne (Or.inl rfl) haV).2 (congrArg Prod.fst e).symm
      · exact (hne (Or.inl rfl) haV).1 (congrArg Prod.fst e).symm
    have hp2b : p₂ ≠ (b, false) := fun e => by
      cases par
      · exact (hne (Or.inr rfl) hbW).1 (congrArg Prod.fst e).symm
      · exact (hne (Or.inr rfl) hbW).2 (congrArg Prod.fst e).symm
    have hfi := h.embeds.1
    set gf : Fin X₀.n × Bool → Fin X.n × Bool := fun p => (f p.1, p.2) with hgf
    have hgfi : Function.Injective gf := fun p q e =>
      Prod.ext (hfi (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
    -- the two weights cancel
    set ω := μ.hitWeight X l with hω
    have hwt : ω (x, true) + ω (y, true) = 0 := by
      have hsum := hpath.altSign_add_apply hbl hp1a (h12 ▸ hp2b)
      rw [h12] at hsum
      simp only [hω, hitWeight, if_pos hxt, if_pos hyt, if_true, Prod.mk_add_mk, add_zero,
        Prod.mk_eq_zero, and_true]
      cases par
      · exact (add_comm _ _).trans hsum
      · exact hsum
    obtain ⟨hkeep, hlast⟩ := skipWeight_pair X.code.nxt ω (a := (x, true)) (b := (y, true))
      (fun e => hxy (congrArg Prod.fst e)) hu hwt
    have e1 : skipListWeight X.code.nxt ω [(y, true), (x, true)] =
        skipWeight (skipPoint X.code.nxt (x, true)) (skipWeight X.code.nxt ω (x, true))
          (y, true) := rfl
    have hz2 : ∀ q ∈ [((x, false) : Fin X.n × Bool), (y, false)],
        skipListWeight X.code.nxt ω [(y, true), (x, true)] q = 0 := by
      intro q hq
      rw [e1, hkeep q (by rintro rfl; simp at hq) (by rintro rfl; simp at hq)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hitWeight_false hxt
      · exact hitWeight_false hyt
    obtain ⟨hsame, hsameL⟩ := skipListWeight_of_eq_zero
      (skipList X.code.nxt [(y, true), (x, true)])
      (skipListWeight X.code.nxt ω [(y, true), (x, true)]) hz2
    have hperm : (GaussCode.passagesOf [x, y]).Perm
        ([((x, false) : Fin X.n × Bool), (y, false)] ++ [(y, true), (x, true)]) := by
      rw [List.perm_ext_iff_of_nodup (GaussCode.nodup_passagesOf h.nodup)
        (by simp [hxy, hxy.symm])]
      intro q
      simp [GaussCode.mem_passagesOf]
      obtain ⟨c, d⟩ := q
      cases d <;> simp [or_comm]
    have hωy : ∀ q : Fin X₀.n × Bool,
        μ.hitWeight X₀ l₀ q = X.code.killListWeight ω [x, y] (gf q) := by
      intro q
      have hq : f q.1 ≠ x ∧ f q.1 ≠ y :=
        ⟨(h.range x).1 (by simp) q.1, (h.range y).1 (by simp) q.1⟩
      rw [GaussCode.killListWeight,
        skipListWeight_perm _ ω hperm (GaussCode.nodup_passagesOf h.nodup),
        skipListWeight_append, hsame, e1,
        hkeep (gf q) (fun e => hq.1 (congrArg Prod.fst e)) (fun e => hq.2 (congrArg Prod.fst e))]
      simp only [hω, hitWeight, h.label, hgf]
      congr 2
      have he := (exists_hitPath_iff h hX₀ hX).2 l₀ l hl₀ hl
      have hfl : (l.filter fun p => p.1 ∉ [x, y]) =
          l.filter fun p => decide (p ≠ p₁) && decide (p ≠ p₂) := by
        refine List.filter_congr fun p hp => ?_
        obtain ⟨c, d⟩ := p
        obtain ⟨rfl, -⟩ := hl.mem hX hp
        simp only [hp₁, hp₂]
        cases par <;> simp [Bool.and_comm]
      rw [← altSign_map hgfi l₀ (q.1, false), ← he, hfl]
      rw [hpath.altSign_filter_pair hbl h12 hp1a hp2b]
      · cases par <;> intro e
        · exact hq.2 (congrArg Prod.fst e)
        · exact hq.1 (congrArg Prod.fst e)
      · cases par <;> intro e
        · exact hq.1 (congrArg Prod.fst e)
        · exact hq.2 (congrArg Prod.fst e)
    have hzeroL : ∀ v ∈ X.code.killListLoopWeight ω [x, y], v = 0 := by
      intro v hv
      rw [GaussCode.killListLoopWeight,
        skipListLoopWeight_perm _ ω hperm (GaussCode.nodup_passagesOf h.nodup),
        skipListLoopWeight_append, Multiset.mem_add] at hv
      rcases hv with hv | hv
      · refine hlast v ?_
        simpa [skipListLoopWeight, skipList, skipListWeight] using hv
      · exact hsameL v hv
    have hmem : ∀ c : Fin W.n, c ∈ ([] : List (Fin W.n)) ↔ g c ∈ [x, y] := by
      intro c
      refine iff_of_false (by simp) fun hc => ?_
      have := hg.name_notMem c
      rw [mem_auxList, not_not] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc
      · exact hxU (hc ▸ this).2
      · exact hxU (hlab ▸ (hc ▸ this).2)
    obtain ⟨f', he, hr, -, hw, hL⟩ := hg₀.exists_embeds hg (f := f) (ys := [x, y]) h.nodup
      h.embeds h.range hωy hzeroL (mem_auxList_iff_of_isRemoval h) List.nodup_nil hmem
    refine WeightedMove.of_embeds he (fun c => ?_) hw (by simpa using hL)
    by_contra hno
    exact absurd ((hr c).2 fun c₀ e => hno ⟨c₀, e⟩) (by simp)

end Markers

end Reidemeister
