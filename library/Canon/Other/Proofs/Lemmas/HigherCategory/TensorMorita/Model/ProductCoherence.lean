import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Level

/-!
# Coherence of nested products of cells

Constraints that agree with comparisons of nested products of cells satisfy the pentagon, the
hexagon and the triangle there, with the objects and morphisms as parameters.

Original citation: Segal, Categories and cohomology theories.
See more: Mandell, An inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4
(after Segal, 1974).
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P] {i j : P} {h : i ≤ j}
  {T U V R TU UV TV VR TUV UVR W : Collage k P}

namespace CollageProduct

variable {t : T.Cell i j h} {u : U.Cell i j h} {v : V.Cell i j h} {r : R.Cell i j h}
  {tu : TU.Cell i j h} {uv : UV.Cell i j h} {tv : TV.Cell i j h} {vr : VR.Cell i j h}
  {tuv : TUV.Cell i j h} {uvr : UVR.Cell i j h} {w : W.Cell i j h}

/-- The pentagon of comparisons. -/
theorem pentagon (Φa : CollageProduct T U TU) (Φb : CollageProduct TU V TUV)
    (Φc : CollageProduct TUV R W) (Φd : CollageProduct U V UV) (Φe : CollageProduct T UV TUV)
    (Φf : CollageProduct UV R UVR) (Φg : CollageProduct T UVR W) (Φp : CollageProduct V R VR)
    (Φq : CollageProduct U VR UVR) (Φr : CollageProduct TU VR W) {a : Φa.obj h t u ⟶ tu}
    {b : Φb.obj h tu v ⟶ tuv} {c : Φc.obj h tuv r ⟶ w} {d : Φd.obj h u v ⟶ uv}
    {e : Φe.obj h t uv ⟶ tuv} {f : Φf.obj h uv r ⟶ uvr} {g : Φg.obj h t uvr ⟶ w}
    {p : Φp.obj h v r ⟶ vr} {q : Φq.obj h u vr ⟶ uvr} {s : Φr.obj h tu vr ⟶ w}
    {α₁ : Φb.obj h (Φa.obj h t u) v ⟶ Φe.obj h t (Φd.obj h u v)}
    {α₂ : Φc.obj h (Φe.obj h t (Φd.obj h u v)) r ⟶ Φg.obj h t (Φf.obj h (Φd.obj h u v) r)}
    {α₂' : Φc.obj h (Φe.obj h t uv) r ⟶ Φg.obj h t (Φf.obj h uv r)}
    {α₃ : Φf.obj h (Φd.obj h u v) r ⟶ Φq.obj h u (Φp.obj h v r)}
    {α₄ : Φc.obj h (Φb.obj h (Φa.obj h t u) v) r ⟶ Φr.obj h (Φa.obj h t u) (Φp.obj h v r)}
    {α₄' : Φc.obj h (Φb.obj h tu v) r ⟶ Φr.obj h tu (Φp.obj h v r)}
    {α₅ : Φr.obj h (Φa.obj h t u) (Φp.obj h v r) ⟶ Φg.obj h t (Φq.obj h u (Φp.obj h v r))}
    {α₅' : Φr.obj h (Φa.obj h t u) vr ⟶ Φg.obj h t (Φq.obj h u vr)}
    (n₂ : Φc.map h (Φe.map h (𝟙 t) d) (𝟙 r) ≫ α₂' = α₂ ≫ Φg.map h (𝟙 t) (Φf.map h d (𝟙 r)))
    (n₄ : Φc.map h (Φb.map h a (𝟙 v)) (𝟙 r) ≫ α₄' =
      α₄ ≫ Φr.map h a (Φp.map h (𝟙 v) (𝟙 r)))
    (n₅ : Φr.map h (Φa.map h (𝟙 t) (𝟙 u)) p ≫ α₅' =
      α₅ ≫ Φg.map h (𝟙 t) (Φq.map h (𝟙 u) p))
    (h₁ : α₁ ≫ Φe.map h (𝟙 t) d ≫ e = Φb.map h a (𝟙 v) ≫ b)
    (h₂ : α₂' ≫ Φg.map h (𝟙 t) f ≫ g = Φc.map h e (𝟙 r) ≫ c)
    (h₃ : α₃ ≫ Φq.map h (𝟙 u) p ≫ q = Φf.map h d (𝟙 r) ≫ f)
    (h₄ : α₄' ≫ Φr.map h (𝟙 tu) p ≫ s = Φc.map h b (𝟙 r) ≫ c)
    (h₅ : α₅' ≫ Φg.map h (𝟙 t) q ≫ g = Φr.map h a (𝟙 vr) ≫ s) :
    (Φc.map h α₁ (𝟙 r) ≫ α₂ ≫ Φg.map h (𝟙 t) α₃) ≫ Φg.map h (𝟙 t) (Φq.map h (𝟙 u) p ≫ q) ≫ g =
      (α₄ ≫ α₅) ≫ Φg.map h (𝟙 t) (Φq.map h (𝟙 u) p ≫ q) ≫ g := by
  simp only [Category.assoc]
  rw [map_comp_assoc Φg, Category.comp_id, h₃, ← Category.comp_id (𝟙 t), ← map_comp_assoc Φg,
    ← map_comp_assoc Φg, ← reassoc_of% n₂, ← reassoc_of% n₅, h₂, h₅, map_id Φa,
    map_comp_assoc Φr, map_comp_assoc Φc, map_comp_assoc Φc, Category.comp_id, Category.comp_id,
    Category.assoc, h₁, Category.id_comp]
  simp only [Category.comp_id]
  rw [← Category.comp_id a, ← Category.id_comp p, ← map_comp_assoc Φr,
    ← map_id Φp, ← reassoc_of% n₄, h₄, map_comp_assoc Φc]
  simp only [Category.comp_id]

/-- The hexagon of comparisons. -/
theorem hexagon (Φa : CollageProduct T U TU) (Φb : CollageProduct TU V W)
    (Φc : CollageProduct U V UV) (Φd : CollageProduct T UV W) (Φe : CollageProduct UV T W)
    (Φf : CollageProduct U T TU) (Φg : CollageProduct T V TV) (Φp : CollageProduct U TV W)
    (Φq : CollageProduct V T TV) {a : Φa.obj h t u ⟶ tu} {b : Φb.obj h tu v ⟶ w}
    {c : Φc.obj h u v ⟶ uv} {d : Φd.obj h t uv ⟶ w} {e : Φe.obj h uv t ⟶ w}
    {f : Φf.obj h u t ⟶ tu} {g : Φg.obj h t v ⟶ tv} {p : Φp.obj h u tv ⟶ w}
    {q : Φq.obj h v t ⟶ tv}
    {α₁ : Φb.obj h (Φa.obj h t u) v ⟶ Φd.obj h t (Φc.obj h u v)}
    {α₂ : Φe.obj h (Φc.obj h u v) t ⟶ Φp.obj h u (Φq.obj h v t)}
    {α₃ : Φb.obj h (Φf.obj h u t) v ⟶ Φp.obj h u (Φg.obj h t v)}
    {σ₁ : Φd.obj h t (Φc.obj h u v) ⟶ Φe.obj h (Φc.obj h u v) t}
    {σ₁' : Φd.obj h t uv ⟶ Φe.obj h uv t} {σ₂ : Φa.obj h t u ⟶ Φf.obj h u t}
    {σ₃ : Φg.obj h t v ⟶ Φq.obj h v t}
    (n : Φd.map h (𝟙 t) c ≫ σ₁' = σ₁ ≫ Φe.map h c (𝟙 t))
    (h₁ : α₁ ≫ Φd.map h (𝟙 t) c ≫ d = Φb.map h a (𝟙 v) ≫ b)
    (h₂ : α₂ ≫ Φp.map h (𝟙 u) q ≫ p = Φe.map h c (𝟙 t) ≫ e)
    (h₃ : α₃ ≫ Φp.map h (𝟙 u) g ≫ p = Φb.map h f (𝟙 v) ≫ b)
    (hs₁ : σ₁' ≫ e = d) (hs₂ : σ₂ ≫ f = a) (hs₃ : σ₃ ≫ q = g) :
    (α₁ ≫ σ₁ ≫ α₂) ≫ Φp.map h (𝟙 u) q ≫ p =
      (Φb.map h σ₂ (𝟙 v) ≫ α₃ ≫ Φp.map h (𝟙 u) σ₃) ≫ Φp.map h (𝟙 u) q ≫ p := by
  simp only [Category.assoc]
  rw [h₂, ← reassoc_of% n, hs₁, h₁, map_comp_assoc Φp, Category.comp_id, hs₃, h₃,
    map_comp_assoc Φb, Category.comp_id, hs₂]

/-- The triangle of comparisons. -/
theorem triangle {E : Collage k P} (Φa : CollageProduct E T T) (Φb : CollageProduct T U W)
    (Φc : CollageProduct E W W) {o : E.Cell i j h} {o' : E.Cell i j h} {l : o ⟶ o'}
    {a : Φa.obj h o' t ⟶ t} {b : Φb.obj h t u ⟶ w} {c : Φc.obj h o' w ⟶ w}
    {α₁ : Φb.obj h (Φa.obj h o t) u ⟶ Φc.obj h o (Φb.obj h t u)}
    {α₁' : Φb.obj h (Φa.obj h o' t) u ⟶ Φc.obj h o' (Φb.obj h t u)}
    {υ₁ : Φc.obj h o (Φb.obj h t u) ⟶ Φb.obj h t u} {υ₁' : Φc.obj h o w ⟶ w}
    {υ₂ : Φa.obj h o t ⟶ t}
    (n : Φb.map h (Φa.map h l (𝟙 t)) (𝟙 u) ≫ α₁' =
      α₁ ≫ Φc.map h l (Φb.map h (𝟙 t) (𝟙 u)))
    (n' : Φc.map h (𝟙 o) b ≫ υ₁' = υ₁ ≫ b)
    (h₁ : α₁' ≫ Φc.map h (𝟙 o') b ≫ c = Φb.map h a (𝟙 u) ≫ b)
    (hυ₁ : υ₁' = Φc.map h l (𝟙 w) ≫ c) (hυ₂ : υ₂ = Φa.map h l (𝟙 t) ≫ a) :
    (α₁ ≫ υ₁) ≫ b = Φb.map h υ₂ (𝟙 u) ≫ b := by
  have e : Φc.map h l b = Φc.map h l (Φb.map h (𝟙 t) (𝟙 u)) ≫ Φc.map h (𝟙 o') b := by
    rw [map_comp, map_id, Category.comp_id, Category.id_comp]
  rw [Category.assoc, ← n', hυ₁, map_comp_assoc, Category.id_comp, Category.comp_id, e,
    Category.assoc, ← reassoc_of% n, h₁, map_comp_assoc, Category.comp_id, hυ₂]

end CollageProduct

end Canon

end
