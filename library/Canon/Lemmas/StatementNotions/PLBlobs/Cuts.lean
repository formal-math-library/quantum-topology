import Canon.Lemmas.StatementNotions.PLBlobs.Fields

/-!
# Fields that split along a configuration of blobs

Let the field `x` split along the configuration `Q`, and let `a` be an innermost blob of `Q`.  Then
the restriction of `x` to `a` can be replaced by every field with the same boundary value; the new
field splits along `Q`, too, and has the same restriction to the blobs that do not contain `a`.

## Main results

* `PLBlob.SystemOfFields.IsCut.replace`, `PLBlob.SystemOfFields.IsCut.replace_comm`,
  `PLBlob.SystemOfFields.IsCut.replace_restrict`: changing the field on innermost blobs.
* `PLBlob.SystemOfFields.IsCut.union`: refining a configuration inside one of its blobs.
* `PLBlob.LocalRelations.mapDomain_mem_relOn`: local relations on bigger blobs.
-/

open Set Function PLTopology

namespace PLBlob

variable {k n : ℕ} {X : Manifold (k + 1)} {a b : Blob X}

namespace Coarsening

variable {M R : Manifold (k + 1)} {h : GluingSequence M X} {i : a.ball → M} {j : R → M}
  (c : Coarsening h b.map) (hi : h.proj ∘ i = a.map)
include hi

theorem le_of_comp_eq {D : Manifold (k + 1)} {d : a.ball → c.inner} {d' : D → c.inner}
    (hd : Manifold.IsSum d d') (hdi : c.a ∘ d = i) : a ≤ b := by
  refine ⟨c.first.proj ∘ d, ⟨_, c.first, .first hd rfl⟩, ?_⟩
  rw [← hi, ← hdi]
  exact funext fun y => (c.proj_a (d y)).symm

theorem exists_lift_of_le (hij : Manifold.IsSum i j) (hab : a ≤ b) :
    ∃ (R' : Manifold (k + 1)) (d : a.ball → c.inner) (d' : R' → c.inner), Manifold.IsSum d d' ∧
      c.a ∘ d = i :=
  (c.exists_lift_or_subset hij).resolve_right (hi ▸ Blob.not_subset_closure (.inl hab))

end Coarsening

namespace SystemOfFields

variable {S : SystemOfFields n} {P Q : Finset (Blob X)} {x x' : S.Field X}

theorem restricts_restrict {d : S.Field b.ball} (h : S.Restricts b.map x d) :
    S.Restricts b.map x (S.restrict b x) :=
  Classical.epsilon_spec_aux _ _ ⟨d, h⟩

theorem restrict_eq {d : S.Field b.ball} (h : S.Restricts b.map x d) : S.restrict b x = d :=
  S.restricts_unique (restricts_restrict h) h

theorem replace_eq {e : S.Field b.ball} (h : S.SameOutside b.map x x')
    (he : S.Restricts b.map x' e) : S.replace b e x = x' := by
  have h' : ∃ x', S.SameOutside b.map x x' ∧ S.Restricts b.map x' e := ⟨x', h, he⟩
  rw [replace, dif_pos h']
  exact h'.choose_spec.1.eq h h'.choose_spec.2 he

theorem bd_replace (b : Blob X) (e : S.Field b.ball) (x : S.Field X) :
    S.bd (S.replace b e x) = S.bd x := by
  rw [replace]
  split_ifs with h
  exacts [h.choose_spec.1.bd_eq.symm, rfl]

/-- A field may be changed on a summand of the first stage of a gluing decomposition. -/
theorem exists_change {R M : Manifold (k + 1)} {i : a.ball → M} {j : R → M}
    {h : GluingSequence M X} {m : S.Field M} (hij : Manifold.IsSum i j) (hi : h.proj ∘ i = a.map)
    (hm : S.Splits h x m) {d e : S.Field a.ball} (hd : S.Restricts a.map x d)
    (he : S.bd d = S.bd e) : ∃ x' m', S.Splits h x' m' ∧ S.Restricts i m' e ∧ S.bd m = S.bd m' ∧
      ∃ r, S.Restricts j m r ∧ S.Restricts j m' r := by
  obtain ⟨m', hm'i, hm'j⟩ := S.exists_sum hij e (S.sumEquiv hij m).2
  have hmj := S.restricts_right hij m
  have hb := S.bd_eq_of_summands hij
    (S.restricts_of_comp hij.isPL_left hm.restricts_proj (hi ▸ hd)) hm'i hmj hm'j he rfl
  obtain ⟨x', hx', -⟩ := S.exists_splits h hm hb
  exact ⟨x', m', hx', hm'i, hb, _, hmj, hm'j⟩

namespace IsCut

theorem mono (hx : S.IsCut Q x) (h : P ⊆ Q) : S.IsCut P x :=
  let ⟨M, s, m, hm, hQ⟩ := hx
  ⟨M, s, m, hm, fun b hb => hQ b (h hb)⟩

theorem restricts (hx : S.IsCut Q x) (hb : b ∈ Q) : S.Restricts b.map x (S.restrict b x) := by
  obtain ⟨M, h, m, hm, hQ⟩ := hx
  obtain ⟨c⟩ := exists_coarsening (hQ b hb)
  obtain ⟨m', d, d₀, r, hm', hd, -⟩ := c.splits S hm
  exact restricts_restrict (c.rest_comp_i ▸ S.restricts_comp hm'.restricts_proj hd)

/-- A gluing decomposition in which a minimal blob of a configuration is a summand of the first
stage. -/
theorem exists_summand (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) :
    ∃ (R M : Manifold (k + 1)) (i : a.ball → M) (j : R → M) (h : GluingSequence M X)
      (m : S.Field M), Manifold.IsSum i j ∧ h.proj ∘ i = a.map ∧ S.Splits h x m ∧
        ∀ b ∈ Q, h.HasPart b.map := by
  obtain ⟨M, h, m, hm, hQ⟩ := hx
  obtain ⟨c⟩ := exists_coarsening (hQ a ha.1)
  obtain ⟨m', d, d₀, r, hm', -⟩ := c.splits S hm
  refine ⟨_, _, c.i, c.j, c.rest, m', c.isSum, c.rest_comp_i, hm', fun b hb => ?_⟩
  obtain ⟨d, hd, hdb⟩ | h := c.parts b.map (hQ b hb)
  · obtain rfl := ha.eq_of_le hb ⟨d, ⟨_, _, hd⟩, hdb⟩
    exact .first c.isSum c.rest_comp_i
  · exact h

theorem replace_of_ne (hx : S.IsCut Q x) (ha : a ∈ Q) {e : S.Field a.ball}
    (he : S.bd (S.restrict a x) ≠ S.bd e) : S.replace a e x = x := by
  rw [SystemOfFields.replace, dif_neg]
  rintro ⟨x', ⟨R, M, i, j, h, m, m', hij, hi, hm, hm', hb, r, hr, hr'⟩, hx'⟩
  exact he (S.bd_eq_of_restricts_summand hij
    (S.restricts_of_comp hij.isPL_left hm.restricts_proj (hi ▸ hx.restricts ha))
      (S.restricts_of_comp hij.isPL_left hm'.restricts_proj (hi ▸ hx')) hb)

/-- The field `x` with another restriction to a minimal blob of a configuration: both fields are
glued from fields that agree outside the blob. -/
theorem exists_replace (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (e : S.Field a.ball) :
    ∃ (R M : Manifold (k + 1)) (i : a.ball → M) (j : R → M) (h : GluingSequence M X)
      (m m' : S.Field M) (r : S.Field R), Manifold.IsSum i j ∧ h.proj ∘ i = a.map ∧
        (∀ b ∈ Q, h.HasPart b.map) ∧ S.Splits h x m ∧ S.Splits h (S.replace a e x) m' ∧
          S.bd m = S.bd m' ∧ S.Restricts j m r ∧ S.Restricts j m' r ∧
            (S.bd (S.restrict a x) = S.bd e → S.Restricts i m' e) := by
  obtain ⟨R, M, i, j, h, m, hij, hi, hm, hQ⟩ := hx.exists_summand ha
  by_cases he : S.bd (S.restrict a x) = S.bd e
  · obtain ⟨x', m', hm', hie, hb, r, hr, hr'⟩ := exists_change hij hi hm (hx.restricts ha.1) he
    have hx' : S.replace a e x = x' :=
      replace_eq ⟨R, M, i, j, h, m, m', hij, hi, hm, hm', hb, r, hr, hr'⟩
        (hi ▸ S.restricts_comp hm'.restricts_proj hie)
    exact ⟨R, M, i, j, h, m, m', r, hij, hi, hQ, hm, hx' ▸ hm', hb, hr, hr', fun _ => hie⟩
  · exact ⟨R, M, i, j, h, m, m, _, hij, hi, hQ, hm, (hx.replace_of_ne ha.1 he).symm ▸ hm, rfl,
      S.restricts_right hij m, S.restricts_right hij m, fun h => absurd h he⟩

theorem replace (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (e : S.Field a.ball) :
    S.IsCut Q (S.replace a e x) :=
  let ⟨_, M, _, _, h, _, m', _, _, _, hQ, _, hm', _⟩ := hx.exists_replace ha e
  ⟨M, h, m', hm', hQ⟩

theorem sameOutside_replace (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (e : S.Field a.ball) :
    S.SameOutside a.map x (S.replace a e x) :=
  let ⟨R, M, i, j, h, m, m', r, hij, hi, _, hm, hm', hb, hr, hr', _⟩ := hx.exists_replace ha e
  ⟨R, M, i, j, h, m, m', hij, hi, hm, hm', hb, r, hr, hr'⟩

theorem restrict_replace_self (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) {e : S.Field a.ball}
    (he : S.bd (S.restrict a x) = S.bd e) : S.restrict a (S.replace a e x) = e :=
  let ⟨_, _, _, _, _, _, _, _, _, hi, _, _, hm', _, _, _, h⟩ := hx.exists_replace ha e
  restrict_eq (hi ▸ S.restricts_comp hm'.restricts_proj (h he))

/-- The boundary value on a blob does not change. -/
theorem bd_restrict_replace (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (hb : b ∈ Q)
    (e : S.Field a.ball) : S.bd (S.restrict b (S.replace a e x)) = S.bd (S.restrict b x) := by
  obtain ⟨R, M, i, j, h, m, m', r, hij, hi, hQ, hm, hm', hbd, -⟩ := hx.exists_replace ha e
  obtain ⟨c⟩ := exists_coarsening (hQ b hb)
  exact c.bd_eq hm' hm hbd.symm ((hx.replace ha e).restricts hb) (hx.restricts hb)

/-- The restriction to a blob that does not contain the minimal blob does not change. -/
theorem restrict_replace (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (hb : b ∈ Q)
    (hab : ¬a ≤ b) (e : S.Field a.ball) : S.restrict b (S.replace a e x) = S.restrict b x := by
  obtain ⟨R, M, i, j, h, m, m', r, hij, hi, hQ, hm, hm', -, hr, hr', -⟩ := hx.exists_replace ha e
  obtain ⟨c⟩ := exists_coarsening (hQ b hb)
  refine restrict_eq (c.restricts hij.isPL_right hij.injective_right ?_ hm hm' hr hr'
    (hx.restricts hb))
  rintro _ ⟨y, rfl⟩
  obtain hs | hs := c.isSum_source.subset_or_subset hij.isPL_left.continuous
  · obtain ⟨R', d, d', hd, hdi⟩ := c.isSum_source.exists_lift hij hs
    exact absurd (c.le_of_comp_eq hi hd hdi) hab
  · refine (IsSum.exists_left_or_right hij (c.a y)).resolve_left fun ⟨z, hz⟩ => ?_
    obtain ⟨w, hw⟩ := hs (mem_range_self z)
    exact IsSum.left_ne_right c.isSum_source y w (hz.symm.trans hw.symm)

/-- A change on a minimal blob is a change on every larger blob. -/
theorem replace_restrict (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (hb : b ∈ Q) (hab : a ≤ b)
    (e : S.Field a.ball) : S.replace b (S.restrict b (S.replace a e x)) x = S.replace a e x := by
  obtain ⟨R, M, i, j, h, m, m', r, hij, hi, hQ, hm, hm', hbd, hr, hr', -⟩ := hx.exists_replace ha e
  obtain ⟨c⟩ := exists_coarsening (hQ b hb)
  refine replace_eq (c.sameOutside hm hm' hbd fun y hy => ?_) ((hx.replace ha e).restricts hb)
  obtain ⟨R', d, d', hd, hdi⟩ := c.exists_lift_of_le hi hij hab
  refine restricts_of_injective hij.isPL_right hij.injective_right c.isSum_source.isPL_right ?_ hr
    hr' hy
  rintro _ ⟨z, rfl⟩
  exact (IsSum.exists_left_or_right hij (c.b z)).resolve_left fun ⟨w, hw⟩ =>
    IsSum.left_ne_right c.isSum_source (d w) z ((congrFun hdi w).trans hw)

/-- Changing a field twice on a minimal blob. -/
theorem replace_replace (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) {e : S.Field a.ball}
    (he : S.bd (S.restrict a x) = S.bd e) (f : S.Field a.ball) :
    S.replace a e (S.replace a f x) = S.replace a e x := by
  obtain ⟨R, M, i, j, h, m, m', r, hij, hi, hQ, hm, hm', hbd, hr, hr', -⟩ := hx.exists_replace ha f
  obtain ⟨y, m'', hm'', hie, hb, r', hr₁, hr₂⟩ := exists_change hij hi hm (hx.restricts ha.1) he
  obtain rfl := S.restricts_unique hr hr₁
  have hy := hi ▸ S.restricts_comp hm''.restricts_proj hie
  rw [replace_eq ⟨R, M, i, j, h, m, m'', hij, hi, hm, hm'', hb, r, hr, hr₂⟩ hy,
    replace_eq ⟨R, M, i, j, h, m', m'', hij, hi, hm', hm'', hbd.symm.trans hb, r, hr', hr₂⟩ hy]

theorem replace_restrict_self (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) :
    S.replace a (S.restrict a x) x = x := by
  obtain ⟨R, M, i, j, h, m, hij, hi, hm, -⟩ := hx.exists_summand ha
  exact replace_eq ⟨R, M, i, j, h, m, m, hij, hi, hm, hm, rfl, _, S.restricts_right hij m,
    S.restricts_right hij m⟩ (hx.restricts ha.1)

/-- Two minimal blobs of a configuration are summands of the first stage of a gluing
decomposition. -/
theorem exists_summands (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (hb : Minimal (· ∈ Q) b)
    (hab : a ≠ b) :
    ∃ (N O R : Manifold (k + 1)) (i : b.ball → N) (o : O → N) (i' : a.ball → O) (r : R → O)
      (h : GluingSequence N X) (m : S.Field N), Manifold.IsSum i o ∧ Manifold.IsSum i' r ∧
        h.proj ∘ i = b.map ∧ h.proj ∘ o ∘ i' = a.map ∧ S.Splits h x m := by
  obtain ⟨R, M, i, j, h, m, hij, hi, hm, hQ⟩ := hx.exists_summand ha
  obtain ⟨c⟩ := exists_coarsening (hQ b hb.1)
  obtain ⟨m', -, -, -, hm', -⟩ := c.splits S hm
  rcases c.isSum_source.subset_or_subset hij.isPL_left.continuous with hr | hr
  · obtain ⟨R', d, d', hd, hdi⟩ := c.isSum_source.exists_lift hij hr
    exact absurd (hb.eq_of_le ha.1 (c.le_of_comp_eq hi hd hdi)) hab
  · obtain ⟨R', d, d', hd, hdi⟩ := (IsSum.symm c.isSum_source).exists_lift hij hr
    refine ⟨_, _, _, c.i, c.j, d, d', c.rest, m', c.isSum, hd, c.rest_comp_i, ?_, hm'⟩
    rw [← hi, ← hdi]
    exact funext fun y => c.rest_j (d y)

/-- Changes on two minimal blobs commute. -/
theorem replace_comm (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (hb : Minimal (· ∈ Q) b)
    (hab : a ≠ b) (e : S.Field a.ball) (f : S.Field b.ball) :
    S.replace a e (S.replace b f x) = S.replace b f (S.replace a e x) := by
  by_cases he : S.bd (S.restrict a x) = S.bd e
  swap
  · rw [hx.replace_of_ne ha.1 he, (hx.replace hb f).replace_of_ne ha.1
      (by rwa [hx.bd_restrict_replace hb ha.1])]
  by_cases hf : S.bd (S.restrict b x) = S.bd f
  swap
  · rw [hx.replace_of_ne hb.1 hf, (hx.replace ha e).replace_of_ne hb.1
      (by rwa [hx.bd_restrict_replace ha hb.1])]
  obtain ⟨N, O, R, i, o, i', r, h, m, hi, hi', hbm, ham, hm⟩ := hx.exists_summands ha hb hab
  -- the four fields, glued from the same field outside the two blobs
  have hf₀ := S.restricts_of_comp hi.isPL_left hm.restricts_proj (hbm ▸ hx.restricts hb.1)
  have hs₀ := S.restricts_right hi m
  have he₀ := S.restricts_of_comp hi'.isPL_left (S.restricts_comp hm.restricts_proj hs₀)
    (g := i') (ham ▸ hx.restricts ha.1)
  have hr₀ := S.restricts_right hi' (S.sumEquiv hi m).2
  obtain ⟨s, hse, hsr⟩ := S.exists_sum hi' e (S.sumEquiv hi' (S.sumEquiv hi m).2).2
  have hs := S.bd_eq_of_summands hi' he₀ hse hr₀ hsr he rfl
  obtain ⟨m₁, hf₁, hs₁⟩ := S.exists_sum hi (S.restrict b x) s
  obtain ⟨m₂, hf₂, hs₂⟩ := S.exists_sum hi f (S.sumEquiv hi m).2
  obtain ⟨m₃, hf₃, hs₃⟩ := S.exists_sum hi f s
  have hb₁ := S.bd_eq_of_summands hi hf₀ hf₁ hs₀ hs₁ rfl hs
  have hb₂ := S.bd_eq_of_summands hi hf₀ hf₂ hs₀ hs₂ hf rfl
  have hb₃ := S.bd_eq_of_summands hi hf₀ hf₃ hs₀ hs₃ hf hs
  obtain ⟨x₁, hx₁, -⟩ := S.exists_splits h hm hb₁
  obtain ⟨x₂, hx₂, -⟩ := S.exists_splits h hm hb₂
  obtain ⟨x₃, hx₃, -⟩ := S.exists_splits h hm hb₃
  have hxb : ∀ {y m' : _}, S.Splits h y m' → S.Restricts i m' f → S.Restricts b.map y f :=
    fun hy hf => hbm ▸ S.restricts_comp hy.restricts_proj hf
  have hxa : ∀ {y m' : _}, S.Splits h y m' → S.Restricts o m' s → S.Restricts a.map y e :=
    fun hy hs => ham ▸ S.restricts_comp hy.restricts_proj (S.restricts_comp hs hse)
  rw [replace_eq ⟨O, N, i, o, h, m, m₂, hi, hbm, hm, hx₂, hb₂, _, hs₀, hs₂⟩ (hxb hx₂ hf₂),
    replace_eq (ham ▸ sameOutside_of_summands hi hi' hx₂ hx₃ (hb₂.symm.trans hb₃) hf₂ hf₃
      (S.restricts_comp hs₂ hr₀) (S.restricts_comp hs₃ hsr)) (hxa hx₃ hs₃),
    replace_eq (ham ▸ sameOutside_of_summands hi hi' hm hx₁ hb₁ hf₀ hf₁
      (S.restricts_comp hs₀ hr₀) (S.restricts_comp hs₁ hsr)) (hxa hx₁ hs₁),
    replace_eq ⟨O, N, i, o, h, m₁, m₃, hi, hbm, hx₁, hx₃, hb₁.symm.trans hb₃, _, hs₁, hs₃⟩
      (hxb hx₃ hf₃)]

/-- Two blobs of a configuration that contain the same blob are nested. -/
theorem le_or_le {c : Blob X} (hx : S.IsCut Q x) (ha : a ∈ Q) (hb : b ∈ Q) (hca : c ≤ a)
    (hcb : c ≤ b) : a ≤ b ∨ b ≤ a := by
  obtain ⟨M, h, m, -, hQ⟩ := hx
  obtain ⟨c₁⟩ := exists_coarsening (hQ a ha)
  obtain ⟨d, hd, hdb⟩ | hb' := c₁.parts b.map (hQ b hb)
  · exact .inr ⟨d, ⟨_, _, hd⟩, hdb⟩
  obtain ⟨c₂⟩ := exists_coarsening hb'
  obtain ⟨R, d, d', hd, hdi⟩ | hr := c₂.exists_lift_or_subset c₁.isSum
  · exact .inl (c₂.le_of_comp_eq c₁.rest_comp_i hd hdi)
  · obtain ⟨t, -, htb⟩ := hcb
    refine absurd (subset_trans ?_ (c₁.rest_comp_i ▸ hr)) (Blob.not_subset_closure (.inr hca))
    exact htb ▸ range_comp_subset_range t b.map

/-- A configuration can be refined inside one of its blobs. -/
theorem union {R : Finset (Blob X)} (hP : S.IsCut P x) (hQ : S.IsCut Q x') (haP : a ∈ P)
    (haQ : a ∈ Q) (hx : S.restrict a x = S.restrict a x') (hle : ∀ b ∈ Q, b ≤ a)
    (hlt : ∀ b ∈ P, b < a → b ∈ Q) (hR : ∀ b ∈ R, b ∈ P ∨ b ∈ Q) : S.IsCut R x := by
  have hx₁ := hP.restricts haP
  have hx₂ := hQ.restricts haQ
  obtain ⟨M₁, h₁, m₁, hm₁, hP⟩ := hP
  obtain ⟨M₂, h₂, m₂, hm₂, hQ⟩ := hQ
  obtain ⟨c₁⟩ := exists_coarsening (hP a haP)
  obtain ⟨c₂⟩ := exists_coarsening (hQ a haQ)
  obtain ⟨m₁', d₁, -, -, hm₁', hd₁, -⟩ := c₁.splits S hm₁
  obtain ⟨m₂', d₂, d₀, -, hm₂', hd₂, -, hd₀, -⟩ := c₂.splits S hm₂
  obtain rfl := S.restricts_unique (c₁.rest_comp_i ▸ S.restricts_comp hm₁'.restricts_proj hd₁) hx₁
  obtain rfl := S.restricts_unique (c₂.rest_comp_i ▸ S.restricts_comp hm₂'.restricts_proj hd₂) hx₂
  obtain ⟨M, i, j, h, hij, hi, hj, hs, hh, hS⟩ := exists_refinement c₂.first c₁.isSum c₁.rest
  obtain ⟨m, hm, -⟩ := hS S hm₁' hd₁ (hx ▸ hd₀)
  have ha : h.HasPart a.map := hh _ (.first c₁.isSum c₁.rest_comp_i)
  have key : ∀ b ∈ Q, h.HasPart b.map := fun b hb => by
    obtain ⟨d, hd, hdb⟩ | hb' := c₂.parts b.map (hQ b hb)
    · rw [← hdb, ← c₁.rest_comp_i]
      exact hs d hd
    · obtain ⟨c⟩ := exists_coarsening hb'
      obtain ⟨R', d, d', hd, hdi⟩ | hr := c.exists_lift_or_subset c₂.isSum
      · exact (hle b hb).antisymm (c.le_of_comp_eq c₂.rest_comp_i hd hdi) ▸ ha
      · exact absurd (c₂.rest_comp_i ▸ hr) (Blob.not_subset_closure (.inr (hle b hb)))
  refine ⟨M, h, m, hm, fun b hb => (hR b hb).elim (fun hb => ?_) (key b)⟩
  obtain ⟨d, hd, hdb⟩ | hb' := c₁.parts b.map (hP b hb)
  · have hba : b ≤ a := ⟨d, ⟨_, _, hd⟩, hdb⟩
    obtain rfl | hlt' := hba.eq_or_lt
    exacts [ha, key b (hlt b hb hlt')]
  · exact hh _ hb'

end IsCut

end SystemOfFields

/-- Gluing the field `x` to the terms of a local relation on a minimal blob gives a local relation
on every larger blob. -/
theorem LocalRelations.mapDomain_mem_relOn {S : SystemOfFields (n + 1)} {K : Type*} [CommRing K]
    (U : LocalRelations S K) {X : Manifold (n + 1)} {a b : Blob X} {Q : Finset (Blob X)}
    {x : S.Field X} (hx : S.IsCut Q x) (ha : Minimal (· ∈ Q) a) (hb : b ∈ Q) (hab : a ≤ b)
    {u : S.Field a.ball →₀ K} (hu : u ∈ U.relOn a x) :
    u.mapDomain (fun e => S.restrict b (S.replace a e x)) ∈ U.relOn b x := by
  obtain ⟨R, M, i, j, h, m, hij, hi, hm, hQ⟩ := hx.exists_summand ha
  obtain ⟨c⟩ := exists_coarsening (hQ b hb)
  obtain ⟨R', d, d', hd, hdi⟩ := c.exists_lift_of_le hi hij hab
  have hp : ∀ y, b.map (c.first.proj y) = h.proj (c.a y) := fun y => (c.proj_a y).symm
  have hm₀ := S.restricts_left c.isSum_source m
  have hr := S.restricts_right hd (S.sumEquiv c.isSum_source m).1
  refine U.ideal _ _ c.first (S.sumEquiv hd (S.sumEquiv c.isSum_source m).1).2 _ hd hu
    fun e he => ?_
  have hxe := (hx.replace ha e).restricts hb
  have hpl := c.first.isPL_proj
  refine ⟨S.restricts_of_comp (hpl.comp hd.isPL_left) hxe ?_,
    S.restricts_of_comp (hpl.comp hd.isPL_right) hxe ?_, hx.bd_restrict_replace ha hb e⟩
  · have h1 := (hx.replace ha e).restricts ha.1
    rw [hx.restrict_replace_self ha (U.bd_eq_of_mem hu e he).symm] at h1
    convert h1 using 1
    rw [← hi, ← hdi]
    exact funext fun y => hp (d y)
  · obtain ⟨x', m', hm', hie, hbd, r, hr₁, hr₂⟩ := SystemOfFields.exists_change hij hi hm
      (hx.restricts ha.1) (U.bd_eq_of_mem hu e he).symm
    rw [SystemOfFields.replace_eq ⟨R, M, i, j, h, m, m', hij, hi, hm, hm', hbd, r, hr₁, hr₂⟩
      (hi ▸ S.restricts_comp hm'.restricts_proj hie)]
    have h2 := S.restricts_comp hm'.restricts_proj (SystemOfFields.restricts_of_injective
      hij.isPL_right hij.injective_right (c.isSum_source.isPL_left.comp hd.isPL_right) ?_ hr₁ hr₂
        (S.restricts_comp hm₀ hr))
    · convert h2 using 1
      exact funext fun y => hp (d' y)
    · rintro _ ⟨y, rfl⟩
      refine (IsSum.exists_left_or_right hij (c.a (d' y))).resolve_left fun ⟨z, hz⟩ => ?_
      rw [← hdi] at hz
      exact IsSum.left_ne_right hd z y (c.isSum_source.injective_left hz)

end PLBlob
